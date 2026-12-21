# Security Policy

## Supported versions

| Version | Supported |
|---|---|
| 1.0.x | Yes |
| < 1.0 | No |

## Reporting a vulnerability

Do **not** open a public issue for security vulnerabilities.

Use GitHub's private vulnerability reporting on this repository:

https://github.com/ydnba-codes/verifiable-architecture/security/advisories/new

Include:

- affected version/commit and operating system;
- the command or library entry point used;
- input files needed to reproduce (remove secrets and personal data);
- impact and whether the issue is in the Lean checker, JSON/schema boundary, CLI, release artifacts, or CI workflows.

We aim to acknowledge reports within two business days and provide a remediation plan or status update within ten business days. Timelines are best-effort for a single-maintainer project.

## Scope and trust model

In scope:

- violations of the documented CLI gate/exit contract, schema checks, waiver/baseline behavior, or report integrity fields;
- crashes, hangs, or unbounded resource use on attacker-controlled JSON inputs;
- bypasses of strict unknown-key rejection, required fields, or declared policy checks;
- supply-chain issues in workflows, release assets, or the the GitHub Action;
- leakage of unexpected local files/secrets through CLI output.

Out of scope unless they demonstrate a concrete bypass:

- self-asserted evidence accepted because the submitter wrote valid fields — the documentation states evidence truth is trusted caller input;
- signatures not being cryptographically verified — documented limitation; the CLI validates presence/completeness only;
- a model's inability to represent unmodeled runtime, security, or distributed semantics;
- secret values that a user deliberately puts into a model file and that the CLI then reports as part of policy/diagnostic output.

## Hardening notes for operators

- Run the CLI with least-privilege CI tokens and read-only checkout permissions.
- Treat architecture JSON and observation files as potentially sensitive: reports include IDs, owners, sources, and problem details.
- Use a trusted `--as-of` supplied by the runner, not a model-authored time.
- Verify release checksums (`SHA256SUMS`) before running downloaded binaries.
- Pin the GitHub Action or Docker image by commit/digest rather than a floating tag.
- Evidence binding fields (`artifactDigest`, `commit`, `issuer`, `signature`) are metadata checks; use external attestation verification if signatures must be trusted.
