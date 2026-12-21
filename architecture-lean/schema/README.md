# JSON Schemas

Closed Draft 2020-12 contracts for inputs, reports, errors, policies, baselines, and runtime observations. Schema version: `1.0.0` (tool version `1.0.0`).

| File | Purpose |
|---|---|
| [`architecture.schema.json`](architecture.schema.json) | `Architecture` input and nested entity definitions |
| [`trade-study.schema.json`](trade-study.schema.json) | `TradeStudy` input |
| [`policy-profile.schema.json`](policy-profile.schema.json) | Partial/custom policy input |
| [`runtime-observations.schema.json`](runtime-observations.schema.json) | Runtime observation array input |
| [`baseline.schema.json`](baseline.schema.json) | Fingerprinted baseline file |
| [`architecture-report.schema.json`](architecture-report.schema.json) | CLI architecture gate report envelope |
| [`trade-report.schema.json`](trade-report.schema.json) | CLI trade-study gate report envelope |
| [`reconcile-report.schema.json`](reconcile-report.schema.json) | CLI reconciliation report envelope |
| [`error.schema.json`](error.schema.json) | CLI error envelope |

## Rules

- **Unknown fields are rejected.** Every object schema sets `additionalProperties: false`. The CLI decoder rejects unknown keys at every depth before defaulting. `--allow-unknown-fields` is an explicit opt-out and may weaken typo protection.
- **Defaults vs required fields.** Top-level `Architecture` fields with Lean defaults may be omitted; the schema annotates them with `default`. Required array-element fields are never synthesized. Optional template fields exist for:
  - `Assessment`: `expiresAt`, `observed`, `observedUnit`, `artifactDigest`, `commit`, `issuer`, `signature`
  - `LifecycleRecord`: `replacedBy`
  - `Waiver`: `rule`
  - `ZoneGateway`: `approver`, `expiresAt`
  - `RuntimeObservation`: `environment`, `collectedAt`, `source`, `digest`
  - `ComponentArtifact`: `digest`
- `$schema` is permitted only at the root of `Architecture` or `TradeStudy` JSON objects.
- Enum values are Lean constructor names (for example `atMost`, `confidentialData`, `module_`).
- Strict policy requires `expiresAt`, `artifactDigest`, `commit`, and `issuer` on assessments. `signature` is optional metadata and is **not cryptographically verified** by the CLI.
- Report envelopes include `schemaVersion`, `toolVersion`, command, input/model/policy SHA-256 digests, profile name, trusted `asOf`, and `timeSource: "cli"`.
- Schemas are enforced independently by `scripts/check_schemas.py` in CI; semantic validation and policy predicates remain authoritative in Lean.
- `architecture.schema.json` retains historical `$defs` entries for tooling compatibility, but cross-file and root references resolve against the absolute `$id` URLs. The independent validator resolves those URLs to local files.
