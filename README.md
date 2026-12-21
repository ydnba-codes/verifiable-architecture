<p align="center">
  <img src="assets/banner.png" alt="Verifiable Architecture" width="100%">
</p>

# Verifiable Architecture

A Lean 4 checker and JSON model for software architecture. The main way to use it is the `verifiable-architecture` agent skill. The skill inspects a repository, writes the architecture model, runs the checker, and reports findings.

## Use the skill

Install [skills/verifiable-architecture/SKILL.md](skills/verifiable-architecture/SKILL.md) into your agent harness, then ask it to model or check an architecture.

Example prompts:

```text
Use verifiable-architecture to model this repository and run the standard gate.
Use verifiable-architecture to validate architecture.json against policy.json.
Use verifiable-architecture to reconcile runtime observations under strict policy.
```

The skill locates or downloads `architecture-check`, builds the model from repository evidence, runs the appropriate gate or trade study, and reports the result. It can also handle waivers, baselines, custom policies, and runtime reconciliation.

### Install with the cross-agent CLI

Requires Node.js 22.20 or newer.

```bash
# Claude Code
npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a claude-code -g -y

# Codex
npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a codex -g -y

# Cursor
npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a cursor -g -y

# OpenCode
npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a opencode -g -y

# Gemini CLI
npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a gemini-cli -g -y

# GitHub Copilot
npx skills add ydnba-codes/verifiable-architecture --skill verifiable-architecture -a github-copilot -g -y
```

Remove `-g` to install into the current project instead. Add more `-a` flags to install for several harnesses at once.

### Install with GitHub CLI

Requires a GitHub CLI version with `gh skill install`.

```bash
gh skill install ydnba-codes/verifiable-architecture verifiable-architecture --agent claude-code --scope user
gh skill install ydnba-codes/verifiable-architecture verifiable-architecture --agent codex --scope user
gh skill install ydnba-codes/verifiable-architecture verifiable-architecture --agent cursor --scope user
gh skill install ydnba-codes/verifiable-architecture verifiable-architecture --agent opencode --scope user
gh skill install ydnba-codes/verifiable-architecture verifiable-architecture --agent gemini-cli --scope user
gh skill install ydnba-codes/verifiable-architecture verifiable-architecture --agent github-copilot --scope user
```

Use `--scope project` to install into the current repository. Add `--pin v1.0.0` to pin the release.

### Harness paths and invocation

| Harness | CLI agent ID | User skill path | Project skill path | Invoke |
|---|---|---|---|---|
| Claude Code | `claude-code` | `~/.claude/skills/verifiable-architecture/SKILL.md` | `.claude/skills/verifiable-architecture/SKILL.md` | `/verifiable-architecture` |
| Codex | `codex` | `~/.agents/skills/verifiable-architecture/SKILL.md` | `.agents/skills/verifiable-architecture/SKILL.md` | `$verifiable-architecture` or `/skills` |
| Cursor | `cursor` | `~/.cursor/skills/verifiable-architecture/SKILL.md` or `~/.agents/skills/...` | `.cursor/skills/verifiable-architecture/SKILL.md` or `.agents/skills/...` | `/` then select `verifiable-architecture` |
| OpenCode | `opencode` | `~/.config/opencode/skills/verifiable-architecture/SKILL.md` or `~/.agents/skills/...` | `.opencode/skills/verifiable-architecture/SKILL.md` or `.agents/skills/...` | `@verifiable-architecture` in OpenCode 2, `/verifiable-architecture` in v1 |
| Gemini CLI | `gemini-cli` | `~/.gemini/skills/verifiable-architecture/SKILL.md` or `~/.agents/skills/...` | `.gemini/skills/verifiable-architecture/SKILL.md` or `.agents/skills/...` | Use `/skills` or ask for `verifiable-architecture` |
| GitHub Copilot | `github-copilot` | `~/.copilot/skills/verifiable-architecture/SKILL.md` or `~/.agents/skills/...` | `.github/skills/verifiable-architecture/SKILL.md`, `.claude/skills/...`, or `.agents/skills/...` | Ask Copilot to use `verifiable-architecture` |

### Install by hand

Clone or download `skills/verifiable-architecture/SKILL.md` into the harness path.

```bash
# Claude Code, personal install
mkdir -p ~/.claude/skills/verifiable-architecture
curl -fsSL https://raw.githubusercontent.com/ydnba-codes/verifiable-architecture/v1.0.0/skills/verifiable-architecture/SKILL.md \
  -o ~/.claude/skills/verifiable-architecture/SKILL.md

# Codex, OpenCode, Gemini CLI, Cursor, and others that read the shared agents path
mkdir -p ~/.agents/skills/verifiable-architecture
curl -fsSL https://raw.githubusercontent.com/ydnba-codes/verifiable-architecture/v1.0.0/skills/verifiable-architecture/SKILL.md \
  -o ~/.agents/skills/verifiable-architecture/SKILL.md
```

For a project install, use the project path from the table and commit the file. Claude Code does not read `.agents/skills`; install to `.claude/skills` for Claude Code and to `.agents/skills` for harnesses that share that folder.

## Use the checker directly

Use this path for CI, scripts, or manual validation without an agent.

### Install the binary

```bash
curl -fsSL https://github.com/ydnba-codes/verifiable-architecture/releases/download/v1.0.0/architecture-check-linux-x86_64 \
  -o architecture-check
chmod +x architecture-check
./architecture-check --version
```

Other assets: `architecture-check-macos-arm64`, `architecture-check-macos-x86_64`, `architecture-check-windows-x86_64.exe`, `SHA256SUMS`, `SBOM.cdx.json`.

Build from source:

```bash
git clone https://github.com/ydnba-codes/verifiable-architecture.git
cd verifiable-architecture/architecture-lean
export PATH="$HOME/.elan/bin:$PATH"
lake build architecture-check
./scripts/verify.sh
```

The toolchain is pinned in `lean-toolchain` (Lean 4.37.1). `lake` installs it through elan.

### Commands

```bash
./architecture-check init --output architecture.json

./architecture-check validate-architecture architecture.json \
  --as-of "$(date +%s)" --standard

./architecture-check validate-architecture architecture.json \
  --as-of "$(date +%s)" --strict --format pretty

./architecture-check validate-architecture architecture.json \
  --as-of "$(date +%s)" --policy policy.json

./architecture-check validate-trade study.json \
  --as-of "$(date +%s)" --strict

./architecture-check reconcile-architecture architecture.json observations.json \
  --as-of "$(date +%s)" --strict --max-observation-age 3600
```

`--as-of` is required and replaces the model's `asOf` value.

| Exit | Meaning |
|---|---|
| `0` | Accepted or clean |
| `1` | Rejected, policy failure, or runtime drift |
| `2` | Usage error |
| `3` | File read or write error |
| `4` | JSON parse, unknown-key, or decode error |

Reports go to stdout or `--output FILE`. Errors go to stderr as JSON.

| Option | Meaning |
|---|---|
| `--minimal`, `--standard`, `--strict`, `--profile NAME` | Policy preset (default `standard`) |
| `--policy FILE` | Partial policy JSON overlaid on standard |
| `--as-of UNIX` | Trusted verification time |
| `--format json\|pretty\|sarif\|junit` | Output format |
| `--output FILE` | Write output to a file |
| `--baseline FILE` / `--write-baseline FILE` | Apply or write a baseline |
| `--max-observation-age SECONDS` | Observation freshness limit |
| `--allow-unknown-fields` | Disable unknown-key rejection |

`validate-architecture -` reads stdin. Flags can appear in any order. `show-policy`, `explain CODE`, `--help`, and `--version` are also available.

## Models and scope

Schemas live in `architecture-lean/schema/`. Unknown keys are rejected at every object level. Optional fields are filled from defaults; required array-element fields are not.

Strict policy adds checks for evidence expiry and binding fields, observed units, gateways with approver and expiry, trust-zone downgrades, production failure domains, decision acceptance status, and metadata coverage. See `architecture-lean/docs/06-json-cli-policy.md`.

Results are about the submitted model and evidence. The CLI does not extract models from source code, verify signatures, authenticate runtime observations, or prove unmodeled properties. See `architecture-lean/docs/03-soundness-and-limits.md` and `architecture-lean/docs/05-coverage.md`.

## CI

- GitHub Action: `action.yml` downloads a release binary and verifies `SHA256SUMS`
- Pre-commit: `.pre-commit-hooks.yaml`
- Container: `Dockerfile`
- SARIF and JUnit output: `--format sarif` and `--format junit`

## Documentation

| Document | Contents |
|---|---|
| [Agent Skill](skills/verifiable-architecture/SKILL.md) | Default agent workflow |
| [Lean library README](architecture-lean/README.md) | Build, CLI, modules, Lean API |
| [Kernel Axioms](architecture-lean/docs/01-axioms.md) | Carrier and ten axioms |
| [Consistency and Independence](architecture-lean/docs/02-consistency-and-independence.md) | Witnesses and independence proofs |
| [Soundness and Limits](architecture-lean/docs/03-soundness-and-limits.md) | Proved guarantees and boundaries |
| [Evidence and Trade-offs](architecture-lean/docs/04-evidence-and-tradeoffs.md) | Evidence status, diagnostics, dominance |
| [Coverage](architecture-lean/docs/05-coverage.md) | Architecture practice mapping |
| [JSON, CLI, and Policy](architecture-lean/docs/06-json-cli-policy.md) | Schemas, commands, policy, waivers, runtime |
| [API Reference](architecture-lean/docs/07-api-reference.md) | Modules, types, theorems |
| [Extending the Library](architecture-lean/docs/08-extending.md) | Adding fields, checks, policies, axioms |

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md). Sign commits with `git commit -s`.

## License

See [LICENSE](LICENSE).
