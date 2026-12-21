# Security Policy

Supported versions: `1.0.x`.

Report vulnerabilities privately through GitHub:

https://github.com/ydnba-codes/verifiable-architecture/security/advisories/new

Include the affected version or commit, operating system, command used, a minimal sanitized input, and the impact.

In scope: gate or exit-code bypasses, schema or unknown-key bypasses, waiver or baseline bypasses, crashes or unbounded resource use on crafted JSON, supply-chain issues in workflows or release assets, and unexpected file or secret disclosure in CLI output.

Out of scope: evidence accepted because the submitter wrote valid declared fields, missing signature verification, unmodeled runtime or security semantics, and secrets deliberately placed in input files and echoed in findings.

Run the CLI with read-only CI tokens, pass `--as-of` from the runner, and verify `SHA256SUMS` before running a release binary.
