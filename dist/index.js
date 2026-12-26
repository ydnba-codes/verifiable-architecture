'use strict';

const { spawnSync } = require('node:child_process');
const crypto = require('node:crypto');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');

function input(name) {
  const exactKey = `INPUT_${name.replace(/ /g, '_').toUpperCase()}`;
  const normalizedKey = `INPUT_${name.replace(/[- ]/g, '_').toUpperCase()}`;
  const value = process.env[exactKey] !== undefined ? process.env[exactKey] : process.env[normalizedKey];
  return (value || '').trim();
}

function splitArgs(value) {
  if (!value) return [];
  const args = [];
  let current = '';
  let quote = null;
  let hasContent = false;
  for (let i = 0; i < value.length; i += 1) {
    const ch = value[i];
    if (quote) {
      if (ch === quote) {
        quote = null;
      } else if (quote === '"' && ch === '\\' && i + 1 < value.length) {
        i += 1;
        current += value[i];
      } else {
        current += ch;
      }
    } else if (ch === "'" || ch === '"') {
      quote = ch;
      hasContent = true;
    } else if (ch === '\\' && i + 1 < value.length) {
      i += 1;
      current += value[i];
      hasContent = true;
    } else if (/\s/.test(ch)) {
      if (hasContent) {
        args.push(current);
        current = '';
        hasContent = false;
      }
    } else {
      current += ch;
      hasContent = true;
    }
  }
  if (hasContent) args.push(current);
  return args;
}

function fail(message) {
  console.error(`architecture-check action: ${message}`);
  process.exit(2);
}

function platformAsset() {
  if (input('version') === '') fail('version input is required');
  if (process.platform === 'linux' && process.arch === 'x64') return 'architecture-check-linux-x86_64';
  if (process.platform === 'darwin' && process.arch === 'x64') return 'architecture-check-macos-x86_64';
  if (process.platform === 'darwin' && process.arch === 'arm64') return 'architecture-check-macos-arm64';
  if (process.platform === 'win32' && process.arch === 'x64') return 'architecture-check-windows-x86_64.exe';
  fail(`unsupported runner platform/arch: ${process.platform}/${process.arch}`);
}

async function fetchText(url) {
  const response = await fetch(url, { redirect: 'follow' });
  if (!response.ok) fail(`failed to download ${url}: HTTP ${response.status}`);
  return await response.text();
}

async function fetchBuffer(url) {
  const response = await fetch(url, { redirect: 'follow' });
  if (!response.ok) fail(`failed to download ${url}: HTTP ${response.status}`);
  return Buffer.from(await response.arrayBuffer());
}

async function ensureBinary() {
  const version = input('version').replace(/^v/, '');
  const asset = platformAsset();
  const cacheRoot = input('cache-dir') || process.env.RUNNER_TOOL_CACHE || path.join(os.tmpdir(), 'architecture-check');
  const dir = path.join(cacheRoot, 'architecture-check', version);
  const destination = path.join(dir, asset);
  if (fs.existsSync(destination)) return destination;
  fs.mkdirSync(dir, { recursive: true });
  const base = `https://github.com/ydnba-codes/verifiable-architecture/releases/download/v${version}`;
  const sums = await fetchText(`${base}/SHA256SUMS`);
  const line = sums.split(/\r?\n/).find((entry) => entry.trim().endsWith(`  ${asset}`) || entry.trim().endsWith(` *${asset}`));
  if (!line) fail(`SHA256SUMS does not contain ${asset} for v${version}`);
  const expected = line.trim().split(/\s+/)[0].toLowerCase();
  if (!/^[0-9a-f]{64}$/.test(expected)) fail(`invalid checksum entry for ${asset}`);
  const data = await fetchBuffer(`${base}/${asset}`);
  const actual = crypto.createHash('sha256').update(data).digest('hex');
  if (actual !== expected) fail(`checksum mismatch for ${asset}: expected ${expected}, got ${actual}`);
  fs.writeFileSync(destination, data, { mode: 0o755 });
  return destination;
}

function parseJsonOutput(text) {
  try {
    return JSON.parse(text);
  } catch {
    return null;
  }
}

function annotate(report) {
  if (!report || typeof report !== 'object') return;
  const commands = [];
  const add = (title, value) => commands.push(`::error title=${String(title).replace(/[%\r\n]/g, ' ')}::${JSON.stringify(value).replace(/%/g, '%25').replace(/\r/g, '%0D').replace(/\n/g, '%0A')}`);
  for (const item of report.validationProblems || []) add('architecture validation', item);
  for (const item of report.policyViolations || []) add('architecture policy', item);
  for (const item of report.problems || []) add('trade-study problem', item);
  for (const item of report.issues || []) add('runtime reconciliation', item);
  for (const line of commands) console.log(line);
}

function summary(report) {
  const status = report.accepted === true || report.clean === true ? 'ACCEPTED' : 'REJECTED';
  return `architecture-check ${report.toolVersion || ''}: ${status} ` +
    `(validation=${(report.validationProblems || []).length}, policy=${(report.policyViolations || []).length}, ` +
    `diagnostics=${(report.diagnosticIssues || []).length}, issues=${(report.issues || []).length}, problems=${(report.problems || []).length})`;
}

async function main() {
  const binary = await ensureBinary();
  const command = input('command') || 'validate-architecture';
  if (!['validate-architecture', 'validate-trade', 'reconcile-architecture'].includes(command)) {
    fail(`unsupported command: ${command}`);
  }
  const file = input('file');
  if (!file) fail('file input is required');
  const args = [command, file];
  if (command === 'reconcile-architecture') {
    const observations = input('observations');
    if (!observations) fail('observations input is required for reconcile-architecture');
    args.push(observations);
  }
  const profile = input('profile') || 'standard';
  if (input('policy')) args.push('--policy', input('policy'));
  else args.push(`--${profile}`);
  const asOf = input('as-of') || String(Math.floor(Date.now() / 1000));
  args.push('--as-of', asOf);
  args.push('--format', input('format') || 'json');
  if (input('baseline')) args.push('--baseline', input('baseline'));
  if (input('max-age')) args.push('--max-observation-age', input('max-age'));
  if (input('output')) args.push('--output', input('output'));
  for (const extra of splitArgs(input('args'))) args.push(extra);

  const result = spawnSync(binary, args, { encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] });
  if (result.error) fail(result.error.message);
  if (result.stderr) process.stderr.write(result.stderr);
  let report = parseJsonOutput(result.stdout);
  const outputPath = input('output');
  if (!report && outputPath && fs.existsSync(outputPath)) {
    report = parseJsonOutput(fs.readFileSync(outputPath, 'utf8'));
  }
  if (result.status !== 0) annotate(report);
  if (outputPath) {
    if (report) console.log(summary(report));
  } else if (result.stdout) {
    process.stdout.write(result.stdout);
  }
  process.exit(result.status ?? 1);
}

if (require.main === module) {
  main().catch((error) => fail(error && error.message ? error.message : String(error)));
} else {
  module.exports = { input, splitArgs, annotate, summary };
}
