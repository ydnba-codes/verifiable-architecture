# JSON, CLI, and Policy

## JSON

`Architecture.IO.Json` defines parsers, default merging, validation helpers, and encoders for `Architecture`, `TradeStudy`, `PolicyProfile`, `RuntimeObservation`, and `BaselineFile`.

Parsing runs in two steps: reject unknown keys, then fill omitted optional fields from defaults. Required fields are never synthesized. Unknown keys fail with a JSON Pointer path such as `$.assessments[0].expires_at`. `--allow-unknown-fields` skips this check; library callers use `parseArchitectureJsonWith true`.

Default templates apply to `Assessment` (`expiresAt`, `observed`, `observedUnit`, `artifactDigest`, `commit`, `issuer`, `signature`), `LifecycleRecord` (`replacedBy`), `Waiver` (`rule`), `ZoneGateway` (`approver`, `expiresAt`), `RuntimeObservation` (`environment`, `collectedAt`, `source`, `digest`), and `ComponentArtifact` (`digest`). `$schema` is allowed at the root of Architecture and TradeStudy objects.

Closed Draft 2020-12 schemas are under `schema/`:

| File | Contents |
|---|---|
| `architecture.schema.json` | `Architecture` and nested entities |
| `trade-study.schema.json` | `TradeStudy`, options, weights, scores, variants |
| `policy-profile.schema.json` | Partial or complete policy files |
| `baseline.schema.json` | Fingerprinted baseline |
| `runtime-observations.schema.json` | Observation array |
| `architecture-report.schema.json` | Architecture CLI report |
| `trade-report.schema.json` | Trade-study CLI report |
| `reconcile-report.schema.json` | Reconciliation CLI report |
| `error.schema.json` | CLI error envelope |

`scripts/check_schemas.py` validates the schemas, examples, CLI outputs, errors, baselines, waivers, reconciliation, and output formats.

## CLI

```text
architecture-check validate-architecture FILE --as-of UNIX [options]
architecture-check validate-trade FILE --as-of UNIX [options]
architecture-check reconcile-architecture FILE OBSERVATIONS --as-of UNIX [options]
architecture-check show-policy [--minimal|--standard|--strict] [--output FILE]
architecture-check init [--output FILE]
architecture-check explain CODE
architecture-check --help | --version
```

`--as-of` is required for gate and reconcile commands and replaces the model's `asOf`. `FILE` can be `-` for stdin. Flags can appear in any order.

| Option | Meaning |
|---|---|
| `--minimal`, `--standard`, `--strict`, `--profile NAME` | Policy preset (default `standard`) |
| `--policy FILE` | Partial policy JSON overlaid on `PolicyProfile.standard`; cannot be combined with preset flags |
| `--as-of UNIX` | Trusted verification time |
| `--format json\|pretty\|sarif\|junit` | Output format (default `json`) |
| `--output FILE` | Write output to a file |
| `--baseline FILE` / `--write-baseline FILE` | Apply or write a baseline |
| `--max-observation-age SECONDS` | Reconciliation freshness limit (default `3600`) |
| `--allow-unknown-fields` | Skip unknown-key rejection |

| Exit | Meaning |
|---|---|
| `0` | Accepted or clean |
| `1` | Rejected, policy failure, or drift |
| `2` | Usage error |
| `3` | I/O error |
| `4` | JSON parse, unknown-key, or decode error |

Reports go to stdout or `--output`. Errors go to stderr and never print a report on stdout:

```json
{
  "schemaVersion": "1.0.0",
  "toolVersion": "1.0.0",
  "command": "validate-architecture",
  "accepted": false,
  "error": {"code": "DECODE_ERROR", "message": "unknown field at $.assessments[0].expires_at"}
}
```

JSON reports add envelope fields to the report object: `schemaVersion`, `toolVersion`, `command`, `inputPath`, `inputSha256`, `modelSha256`, `policySha256`, `profileName`, `asOf`, `timeSource`, `accepted`, and `rawAccepted`. Architecture reports also have `baselineApplied`, `baselineEntries`, `baselinedFindings`, `waivedPolicyViolationCount`, and optional `baselineWritten`. Reconcile reports have `observationsPath`, `observationsSha256`, and `maxObservationAge`.

Report types:

- `ArchitectureGateReport`: `profile`, `architectureValid`, `kernelOk`, `aligned`, `archOk`, `validationProblems`, `diagnosticIssues`, `invalidAssessments`, `policyViolations`, `waivedPolicyViolations`, `accepted`.
- `TradeStudyGateReport`: `profile`, `problems`, `wellFormed`, `report`, `weightedFrontier`, `weightedChosenDominatedBy`, `accepted`.
- `RuntimeReconciliationReport`: `profile`, `architectureValid`, `gateAccepted`, `policyViolations`, `issues`, `clean`.

`--format pretty` prints a grouped summary. `--format sarif` emits SARIF 2.1.0 for `validate-architecture`. `--format junit` emits one testcase with failure details.

`show-policy` prints a resolved profile. `init` writes a starter model that passes `standard` at `--as-of 10`. `explain CODE` prints remediation text for common codes.

## Fixtures

| Fixture | Expected result |
|---|---|
| `verified_architecture.json` | Strict gate accepts |
| `invalid_architecture.json` | Rejects with kernel and diagnostic findings |
| `minimal_architecture.json` | Minimal gate accepts |
| `verified_trade_study.json` | Strict trade gate accepts |
| `minimal_trade_study.json` | Standard trade gate accepts |
| `duplicate_option_trade_study.json` | Rejects with `duplicateOption` |
| `malformed.json` | Exit 4, `DECODE_ERROR` |
| `typo_unknown_field.json` | Exit 4, unknown field at assessment |
| `runtime_observations.json` | Clean reconcile |
| `runtime_observations_drifted.json` | Drift, exit 1 |
| `custom_policy.json` | Rejects verified architecture under added minimums |
| `schema_invalid_assessment.json` | Exit 4, missing required fields |
| `schema_invalid_trade_study.json` | Exit 4, missing `architecture` |
| `schema_invalid_variant.json` | Exit 4, missing variant `architecture` |

`scripts/check_schemas.py` also generates cases for baseline write/apply, matching and non-matching waivers, evidence binding, freshness, partial observations, exit codes, stdin, flag order, SARIF, JUnit, pretty output, init, help, version, `show-policy`, `explain`, and a 200-component model.

## Runtime reconciliation

`RuntimeObservation` has required `component`, `unit`, and `artifactVersion`, plus optional `environment`, `collectedAt`, `source`, and `digest`. `ComponentArtifact` declares expected `version` and optional `digest` per component.

`runtimeIssuesFor A now maxAge requireProvenance observations` reports:

- `unknownComponent`, `unknownUnit`, `unplacedObservation`
- `versionMismatch` against `ComponentArtifact.version`, falling back to `modelVersion`
- `digestMismatch`, `environmentMismatch`
- `duplicateObservation`, `conflictingObservation`
- `missingPlacement`, `missingComponent`
- `missingObservationSource`, `missingObservationTimestamp`, `futureObservation`, `staleObservation` when provenance checks are enabled

`runtimeReconciliationReportWith P now maxAge requireProvenance A observations` sets `gateAccepted` from `gateReport P A` and `clean := gateAccepted && issues.isEmpty`. The CLI passes `--as-of` as `now`, `--max-observation-age`, and enables provenance checks.

## Validation

`Validation.lean` defines `ValidationProblem` (`kernelAxiom`, `duplicateEntity`, `danglingReference`, `invalidConstraint`), `EntitySort`, `ConstraintCode`, `architectureValidationProblems`, `architectureValid`, `CheckedArchitecture`, `checkArchitecture`, `tradeStudyProblems`, `tradeStudyWellFormed`, `CheckedTradeStudy`, and `checkTradeStudy`.

`tradeStudyProblems` covers architecture problems, duplicate options, unknown or duplicate satisfied goals, missing chosen options, goal weights, weighted options, score goals, score intervals, variant coverage, variant architecture problems, and variant satisfaction mismatches.

## Policy

`PolicyProfile` fields and defaults:

| Field | Default | minimal | standard | strict |
|---|---|---|---|---|
| `requireOwnerPrincipals` | true | false | true | true |
| `requireDecisionRecords` | false | false | true | true |
| `requireDecisionLinks` | false | false | true | true |
| `requireNoCrossOwnerReads` | false | false | false | true |
| `requireModulePolicy` | false | false | true | true |
| `forbidSelfConnectors` | false | false | false | true |
| `requireConnectorContracts` | false | false | false | true |
| `requireDeploymentDomains` | false | false | false | true |
| `requireSecurityPolicy` | false | false | false | true |
| `requireQuantitativeTargets` | false | false | false | true |
| `rejectExpiredWaivers` | true | false | true | true |
| `rejectRetiredInUse` | true | false | true | true |
| `rejectDeprecatedWithoutReplacement` | false | false | false | true |
| `rejectIncompleteMigrations` | false | false | false | true |
| `requireOptionVariants` | false | false | false | true |
| `requireModuleCoverage` | false | false | false | true |
| `requireLifecycleCoverage` | false | false | false | true |
| `requireEvidenceExpiry` | false | false | false | true |
| `requireEvidenceBinding` | false | false | false | true |
| `minComponents` | 0 | 0 | 1 | 1 |
| `minGoals` | 0 | 0 | 1 | 1 |
| `minScenarios` | 0 | 0 | 1 | 1 |
| `minDecisions` | 0 | 0 | 0 | 1 |
| `minTradeOptions` | 0 | 0 | 0 | 2 |

Custom policy files are partial JSON objects overlaid on `PolicyProfile.standard`.

Fields used by checks:

- `DecisionRecord.status`: only `.accepted` records satisfy policy.
- `ScenarioThreshold.unit`: strict evidence needs matching `observedUnit`.
- `TrustZone.trustLevel`: a cross-zone connector cannot lower trust.
- `ZoneGateway.approver` and `expiresAt`: approval needs a declared principal approver and `A.asOf <= expiresAt`.
- `Environment.kind`: production environments need a unit with a failure domain.
- `Waiver.subject`, `rule`, and `expiresAt`: waivers are matched and time-bounded.

`rawPolicyViolations` computes violations. `policyViolations` filters them through active waivers. `waivedPolicyViolations` lists suppressed findings.

Baselines store SHA-256 fingerprints of validation, policy, and goal findings. `--baseline` accepts only recorded fingerprints. New findings fail. Kernel violations cannot be baselined. `--write-baseline` writes the baseline and evaluates with it applied.

## Limits

- Evidence binding fields, approver IDs, and signatures are declared metadata. The CLI does not verify signatures or artifact bytes.
- Custom policies do not add new predicates; new checks need Lean changes.
- Trade-study gates check trade problems and variant/option coverage. They do not apply every architecture policy to the embedded architecture.
- There are no importers for source code, IaC, OpenAPI, C4, or Backstage.
- `Environment.kind` is used only for production failure-domain coverage.
- There is no JSON round-trip theorem in Lean.
