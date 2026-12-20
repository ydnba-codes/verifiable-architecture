# JSON Schemas

- [`architecture.schema.json`](architecture.schema.json) — JSON encoding of `Architecture`.
- [`trade-study.schema.json`](trade-study.schema.json) — JSON encoding of `TradeStudy` and its options/variants.

Schema version: `1.0` (matching library version `1.0.0`).

## Decoding rules

- Omitted top-level `Architecture` fields with defaults are filled before decoding.
- Nested architecture objects inside an existing `TradeStudy` or option variant receive the same field defaults.
- Only optional fields of `Assessment` (`expiresAt`, `observed`) and `LifecycleRecord` (`replacedBy`) are templated.
- Required fields are never synthesized. Missing `Assessment.artifactVersion`/`recordedAt` (or other required assessment fields), missing `TradeStudy.architecture`, and missing variant `optionId`/`architecture` are JSON decode errors (CLI exit `2`).
- Enum values are Lean constructor names (for example `atMost`, `confidentialData`, `module_`).
- Unknown extra fields are ignored by the derived decoder; schemas keep `additionalProperties: true` to match.
- Schemas describe the interchange shape and are tooling/documentation. The authoritative checks are the Lean validation and policy predicates and the CLI gate report.
