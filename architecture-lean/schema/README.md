# JSON Schemas

Closed Draft 2020-12 schemas. Schema version `1.0.0`, tool version `1.0.0`.

| File | Purpose |
|---|---|
| [`architecture.schema.json`](architecture.schema.json) | `Architecture` input and nested entities |
| [`trade-study.schema.json`](trade-study.schema.json) | `TradeStudy` input |
| [`policy-profile.schema.json`](policy-profile.schema.json) | Partial or custom policy input |
| [`runtime-observations.schema.json`](runtime-observations.schema.json) | Runtime observation array |
| [`baseline.schema.json`](baseline.schema.json) | Fingerprinted baseline |
| [`architecture-report.schema.json`](architecture-report.schema.json) | Architecture gate report |
| [`trade-report.schema.json`](trade-report.schema.json) | Trade-study report |
| [`reconcile-report.schema.json`](reconcile-report.schema.json) | Reconciliation report |
| [`error.schema.json`](error.schema.json) | CLI error envelope |

Rules:

- Every object sets `additionalProperties: false`. The CLI rejects unknown keys before defaulting.
- Top-level `Architecture` fields with Lean defaults can be omitted. Required array-element fields cannot.
- Optional fields with JSON templates: `Assessment` (`expiresAt`, `observed`, `observedUnit`, `artifactDigest`, `commit`, `issuer`, `signature`), `LifecycleRecord` (`replacedBy`), `Waiver` (`rule`), `ZoneGateway` (`approver`, `expiresAt`), `RuntimeObservation` (`environment`, `collectedAt`, `source`, `digest`), `ComponentArtifact` (`digest`).
- `$schema` is allowed at the root of `Architecture` and `TradeStudy` objects.
- Enum values are Lean constructor names, for example `atMost`, `confidentialData`, `module_`.
- Strict policy requires `expiresAt`, `artifactDigest`, `commit`, and `issuer` on assessments. `signature` is optional and not verified by the CLI.
- Report envelopes include `schemaVersion`, `toolVersion`, input/model/policy SHA-256, profile name, `asOf`, and `timeSource`.
- `scripts/check_schemas.py` validates examples, CLI outputs, errors, baselines, and formats in CI.
