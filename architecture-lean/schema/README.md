# JSON Schemas

This folder contains the JSON Schema contracts for inputs and outputs. They use Draft 2020-12 and the schema version is `1.0.0`.

## Input schemas

`architecture.schema.json` describes an `Architecture` model and its nested entities. `trade-study.schema.json` describes a `TradeStudy`, including options, weights, score intervals, and variants. `policy-profile.schema.json` describes a partial or complete policy file. `baseline.schema.json` describes a fingerprint baseline. `runtime-observations.schema.json` describes the observation array passed to reconciliation.

## Output schemas

`architecture-report.schema.json` describes the JSON report from an architecture gate run. `trade-report.schema.json` describes a trade-study report. `reconcile-report.schema.json` describes a reconciliation report. `error.schema.json` describes the error envelope written to stderr when a command fails before producing a report.

## How the schemas behave

Every object schema is closed with `additionalProperties: false`. The CLI checks unknown keys before defaulting, so a misspelled field fails with a JSON Pointer path rather than being silently dropped.

Fields with Lean defaults can be omitted at the top level of an `Architecture`. Optional fields inside array elements use templates in `Architecture/IO/Json.lean`. Assessments can omit `expiresAt`, `observed`, `observedUnit`, `artifactDigest`, `commit`, `issuer`, and `signature`. Lifecycle records can omit `replacedBy`. Waivers can omit `rule`. Zone gateways can omit `approver` and `expiresAt`. Observations can omit `environment`, `collectedAt`, `source`, and `digest`. Component artifacts can omit `digest`.

`$schema` is allowed at the root of an Architecture or TradeStudy object so editors can associate the file with a schema. Enum values use the Lean constructor names, such as `atMost`, `confidentialData`, or `module_`.

Strict policy requires `expiresAt`, `artifactDigest`, `commit`, and `issuer` on assessments. The `signature` field is part of the shape but is not verified by the CLI.

Report envelopes include the schema version, tool version, command, input and model and policy SHA-256 hashes, the profile name, the trusted `asOf` value, and `timeSource`.

## How they are checked

`architecture-lean/scripts/check_schemas.py` validates the example fixtures, runs the compiled CLI, and checks the resulting reports, errors, baselines, policies, and output formats against these schemas. It uses only Python's standard library.
