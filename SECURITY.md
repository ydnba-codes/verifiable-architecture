# Security Policy

Version `1.0.x` is supported.

Report vulnerabilities privately through GitHub:

https://github.com/ydnba-codes/verifiable-architecture/security/advisories/new

Please include the affected version or commit, operating system, the command you ran, a minimal sanitized input, and the impact you observed.

Security reports are most useful when they show a concrete bypass or unsafe behavior. In scope are gate or exit-code bypasses, schema or unknown-key bypasses, waiver or baseline bypasses, crashes or unbounded resource use on crafted JSON, supply-chain problems in workflows or release assets, and unexpected disclosure of local files or secrets in CLI output.

The trusted input model is intentional. A model can satisfy the checker by declaring valid evidence fields, because the checker validates declarations rather than running tests or checking signatures. That is not a vulnerability by itself. Missing cryptographic signature verification and unmodeled runtime or security semantics are also documented limits, not separate defects.

When you run the tool, give it read-only CI tokens, pass `--as-of` from the runner, and verify the downloaded binary against `SHA256SUMS` before executing it.
