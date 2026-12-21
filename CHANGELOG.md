# Changelog

All notable changes to Verifiable Architecture are recorded here. Versions follow semantic versioning for the Lean library, CLI options, JSON Schemas, and report envelopes.

## [1.0.0] — 2026-12-21

First tagged release of the standalone checker and Lean library.

### Added

- **Standalone CLI:** `validate-architecture`, `validate-trade`, `reconcile-architecture`, `show-policy`, `init`, `explain`, `--help`, and `--version`.
- **Trusted-time gates:** required `--as-of UNIX` overrides model-authored time for every gate and reconciliation run.
- **Strict JSON contract:** unknown keys are rejected at every nesting level with JSON Pointer paths; `--allow-unknown-fields` is an explicit opt-out.
- **Closed Draft 2020-12 schemas:** input, policy, baseline, observation, report, and error schemas under `architecture-lean/schema/`, validated independently by `scripts/check_schemas.py`.
- **Versioned CLI envelopes:** `schemaVersion`, `toolVersion`, command, input/model/policy SHA-256, profile, trusted time, and report metadata. Pure Lean SHA-256 implementation in `Architecture/IO/Sha256.lean`.
- **Custom policy files:** `--policy FILE` overlays partial JSON on `PolicyProfile.standard`; `show-policy` prints resolved profiles.
- **Real waivers:** expiration, optional rule matching, and subject matching; suppressed findings appear in `waivedPolicyViolations`.
- **Baselines:** `--baseline FILE` and `--write-baseline FILE` for fingerprinted legacy validation/policy/goal findings; kernel violations stay blocking.
- **Evidence hardening:** optional `observedUnit`, `artifactDigest`, `commit`, `issuer`, and `signature` fields; strict policy requires expiry and digest/commit/issuer metadata (presence-checked, not cryptographically verified).
- **Policy field enforcement:** decision status must be `accepted`; threshold units are checked; trust-zone downgrades and gateway approver/expiry are checked; production environments need a unit with a failure domain.
- **Runtime reconciliation hardening:** placement coverage, per-component `ComponentArtifact` version/digest expectations, environment matching, duplicate/conflict detection, observation source/timestamp/freshness checks, and policy-aware `clean`.
- **Output formats:** JSON, pretty text, SARIF 2.1.0 (architecture gate), JUnit XML, `--output FILE`, stdin (`-`), and order-independent flags.
- **Exit-code contract:** `0` accepted/clean, `1` rejected/drift, `2` usage, `3` I/O, `4` JSON/decode; errors on stderr as schema-validated envelopes.
- **CI and distribution:** Linux/macOS/Windows CI, pinned actions and elan installer checksum, caching, least-privilege permissions, tagged release workflow with standalone binaries, `SHA256SUMS`, CycloneDX SBOM metadata, Node 20 GitHub Action, Dockerfile, and pre-commit hook.
- **Project files:** CHANGELOG, SECURITY, ROADMAP, SUPPORT, CODE_OF_CONDUCT, CODEOWNERS, issue/PR templates, citation metadata, DCO check, and expanded documentation.

### Changed

- CLI errors now go to stderr and use distinct exit codes instead of overloading exit `2`.
- `RuntimeReconciliationReport` now includes `profile`, `gateAccepted`, and `policyViolations`; `clean` requires gate acceptance and zero runtime issues.
- `Architecture.added componentArtifacts`; `Assessment`, `Waiver`, `ZoneGateway`, and `RuntimeObservation` gained optional metadata fields.
- `verify.sh` now runs the independent schema/CLI contract suite and updated fixtures.
- Documentation now states remaining limits explicitly: no cryptographic signature verification, no source/IaC/OpenAPI/C4/Backstage extraction, no full reflection for additional layers, and no runtime telemetry authentication.

### Known limitations

- `LICENSE` remains the custom source-available MITNC-1.0 terms (including the Claude/Anthropic exclusion); it is not OSI-approved.
- Evidence and gateway metadata are checked for presence/consistency, not cryptographically signed or bound to verified artifact bytes.
- Additional semantic layers beyond the kernel retain executable checks and examples rather than full declarative-spec reflection theorems.
- No first-party importers for Structurizr/C4, Backstage, OpenAPI, or IaC.
- Single named maintainer; bus factor remains a risk for an org-wide default tool.
