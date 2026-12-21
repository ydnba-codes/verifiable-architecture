# JSON, CLI, and Policy Profiles

This document specifies JSON encoding, strict decoding, the `architecture-check`
CLI, output contracts, waivers and baselines, runtime reconciliation, and policy
profiles. Evidence and trade semantics are in
[Evidence, Alignment, and Trade-offs](04-evidence-and-tradeoffs.md); the symbol
list is in [API Reference](07-api-reference.md); extending fields, checks,
policies, or axioms is covered in [Extending the Library](08-extending.md).

## 1. JSON encoding and strict decoding

All carrier types derive `ToJson` and `FromJson` in
`Architecture/Kernel/Syntax.lean`; trade-study types derive them in
`Architecture/Semantics/Tradeoffs.lean`. Enum values use Lean constructor names
(for example `atMost`, `confidentialData`, `module_`). Encoding uses derived
deterministic object key order and compact JSON via
`Architecture.IO.Json.encodeJson`.

`Architecture.IO.Json` provides:

- `parseArchitectureJson` / `parseArchitectureJsonWith (allowUnknown : Bool)`
- `parseTradeStudyJson` / `parseTradeStudyJsonWith`
- `parsePolicyJson` / `parsePolicyJsonWith`
- `parseBaselineJson` / `parseBaselineJsonWith`
- `parseRuntimeObservationsJson` / `parseRuntimeObservationsJsonWith`
- `encodeArchitecture`, `encodeTradeStudy`, `encodePolicyProfile`,
  `encodeArchitectureReport`, `encodeTradeStudyReport`, `encodeBaselineFile`,
  `encodeJson`

### Unknown fields and strict defaults

Unknown keys are rejected at every object level with a JSON Pointer path such as
`$.assessments[0].expires_at` or `$.architecture.components`. This applies to
architectures, nested architecture variants, trade-study objects, policy files,
baselines, and runtime observations. `--allow-unknown-fields` is an explicit
CLI opt-out; library callers use the `...With true` parser.

After strict key checking, default merging fills omitted optional fields:
`mergeArchitectureDefaults` overlays `toJson ({} : Architecture)` and templates
optional fields for `assessments`, `lifecycle`, `waivers`, and `zoneGateways`.
`mergeTradeStudyDefaults` fills optional trade-study fields and normalizes
nested architecture objects. Required fields are never synthesized.

New or newly validated optional fields:

| Type | Optional fields |
|---|---|
| `Assessment` | `expiresAt`, `observed`, `observedUnit`, `artifactDigest`, `commit`, `issuer`, `signature` |
| `LifecycleRecord` | `replacedBy` |
| `Waiver` | `rule` |
| `ZoneGateway` | `approver`, `expiresAt` |
| `RuntimeObservation` | `environment`, `collectedAt`, `source`, `digest` |
| `ComponentArtifact` | `digest` (with required `component`, `version`) |

`$schema` is allowed only at the root of an Architecture or TradeStudy JSON
object. Examples include it so editors can validate and autocomplete.

### Schemas

Schemas are closed (`additionalProperties: false`) Draft 2020-12 documents and
are enforced by an independent validator in `scripts/check_schemas.py`:

| File | Contents |
|---|---|
| [`schema/architecture.schema.json`](../schema/architecture.schema.json) | `Architecture`, nested entity schemas, defaults, `componentArtifacts`, optional evidence/gateway fields |
| [`schema/trade-study.schema.json`](../schema/trade-study.schema.json) | `TradeStudy`, options, weights, scores, variants |
| [`schema/policy-profile.schema.json`](../schema/policy-profile.schema.json) | Partial or complete policy files |
| [`schema/baseline.schema.json`](../schema/baseline.schema.json) | Fingerprinted baseline file |
| [`schema/runtime-observations.schema.json`](../schema/runtime-observations.schema.json) | Observation array input |
| [`schema/architecture-report.schema.json`](../schema/architecture-report.schema.json) | Architecture CLI report envelope |
| [`schema/trade-report.schema.json`](../schema/trade-report.schema.json) | Trade-study CLI report envelope |
| [`schema/reconcile-report.schema.json`](../schema/reconcile-report.schema.json) | Reconciliation CLI report envelope |
| [`schema/error.schema.json`](../schema/error.schema.json) | CLI error envelope |
| [`schema/README.md`](../schema/README.md) | Schema conventions and defaulting rules |

Parsing, defaulting, schema conformance, and report schemas are tested, but
there is no general JSON round-trip theorem in Lean.

## 2. CLI contract

`CheckMain.lean` builds the `architecture-check` executable:

```text
architecture-check validate-architecture FILE --as-of UNIX [options]
architecture-check validate-trade FILE --as-of UNIX [options]
architecture-check reconcile-architecture FILE OBSERVATIONS --as-of UNIX [options]
architecture-check show-policy [--minimal|--standard|--strict] [--output FILE]
architecture-check init [--output FILE]
architecture-check explain CODE
architecture-check --help | --version
```

Flags are order-independent. `FILE` may be `-` to read stdin. `--as-of` is
required for all three gate/reconcile commands and overrides the model's `asOf`
field; model-controlled time is never used by the CLI gate.

Options:

| Option | Meaning |
|---|---|
| `--minimal`, `--standard`, `--strict`, `--profile NAME` | Select a preset (default `standard`) |
| `--policy FILE` | Load partial policy JSON overlaid on `PolicyProfile.standard`; mutually exclusive with preset flags |
| `--as-of UNIX` | Required trusted verification time |
| `--format json\|pretty\|sarif\|junit` | Output format (default `json`) |
| `--output FILE` | Write output to a file |
| `--baseline FILE` / `--write-baseline FILE` | Apply or write a fingerprinted legacy baseline |
| `--max-observation-age SECONDS` | Freshness bound for reconcile (default `3600`) |
| `--allow-unknown-fields` | Opt out of unknown-key rejection |

### Exit codes and streams

| Exit | Meaning |
|---|---|
| `0` | Accepted (`validate-*`) or clean (`reconcile-architecture`) |
| `1` | Rejected, drift, or policy failure |
| `2` | Usage error, missing/invalid flag, mutually exclusive options |
| `3` | I/O error reading or writing a file |
| `4` | JSON parse or decode error, including unknown fields and invalid policy/baseline/observation data |

Reports go to stdout (or `--output FILE`). Errors go to stderr as a JSON error
envelope and never print report JSON to stdout:

```json
{
  "schemaVersion": "1.0.0",
  "toolVersion": "1.0.0",
  "command": "validate-architecture",
  "accepted": false,
  "error": {"code": "DECODE_ERROR", "message": "unknown field at $.assessments[0].expires_at"}
}
```

Successful JSON reports merge report fields with an envelope:

- `schemaVersion`, `toolVersion`, `command`, `inputPath`
- `inputSha256`, `modelSha256`, `policySha256` (SHA-256 hex)
- `profileName`, `asOf`, `timeSource: "cli"`
- `accepted`, `rawAccepted`
- Architecture reports add `baselineApplied`, `baselineEntries`,
  `baselinedFindings`, `waivedPolicyViolationCount`, optional `baselineWritten`
- Reconcile reports add `observationsPath`, `observationsSha256`,
  `maxObservationAge`

The underlying Lean report structures remain available through the Lean API.

`ArchitectureGateReport` fields: `profile`, `architectureValid`, `kernelOk`,
`aligned`, `archOk`, `validationProblems`, `diagnosticIssues`,
`invalidAssessments`, `policyViolations`, `waivedPolicyViolations`, `accepted`.

`TradeStudyGateReport` fields: `profile`, `problems`, `wellFormed`, `report`,
`weightedFrontier`, `weightedChosenDominatedBy`, `accepted`.

`RuntimeReconciliationReport` fields: `profile`, `architectureValid`,
`gateAccepted`, `policyViolations`, `issues`, `clean`.

### Output formats

- `json`: compact JSON envelope, deterministic key order.
- `pretty`: human-readable grouped summary with validation/policy/diagnostic or
  runtime issue lists.
- `sarif`: SARIF 2.1.0 for `validate-architecture`, with rule IDs, messages,
  locations, and integrity properties. Validated structurally in CI.
- `junit`: JUnit XML testsuite with one testcase and failure details.

### Explain and init

`architecture-check init` writes a schema-linked starter model. It omits
`$schema`-invalid keys and passes the `standard` gate at `--as-of 10`.
`architecture-check explain CODE` prints remediation for common codes such as
`selfConnector`, `unauthorizedCrossZone`, `unboundEvidence`, `coverageShortfall`,
`missingPlacement`, `staleObservation`, and `conflictingObservation`.

## 3. Fixtures and contract checks

`scripts/check_schemas.py` validates examples against schemas and runs the CLI
to validate emitted reports, errors, baselines, reconciliation, init, stdin,
flag order, and help/version. `scripts/verify.sh` calls it.

| Fixture | Purpose and exercised behavior |
|---|---|
| [`verified_architecture.json`](../examples/verified_architecture.json) | Strict-policy architecture with expiry/binding metadata, gateway approval, units, component artifact digests; `--strict` accepts (exit `0`) |
| [`invalid_architecture.json`](../examples/invalid_architecture.json) | Non-owner write/read causes kernel violation and diagnostics; rejects (exit `1`) |
| [`minimal_architecture.json`](../examples/minimal_architecture.json) | Minimal carrier with omitted defaulted fields; accepts under `--minimal` (exit `0`) |
| [`verified_trade_study.json`](../examples/verified_trade_study.json) | Two options with matching variant architectures; `validate-trade --strict` accepts (exit `0`) |
| [`minimal_trade_study.json`](../examples/minimal_trade_study.json) | Trade study without variants; default gate accepts (exit `0`) |
| [`duplicate_option_trade_study.json`](../examples/duplicate_option_trade_study.json) | Duplicate option ID; rejected with `duplicateOption` (exit `1`) |
| [`malformed.json`](../examples/malformed.json) | Invalid JSON syntax; `DECODE_ERROR` (exit `4`) |
| [`typo_unknown_field.json`](../examples/typo_unknown_field.json) | Misspelled `expires_at`; strict unknown-key rejection (exit `4`) |
| [`runtime_observations.json`](../examples/runtime_observations.json) | Matching observations with timestamp/source/digest; reconciliation clean (exit `0`) |
| [`runtime_observations_drifted.json`](../examples/runtime_observations_drifted.json) | Unknown unit, version/digest drift, and missing placement; reconciliation not clean (exit `1`) |
| [`custom_policy.json`](../examples/custom_policy.json) | Partial policy overlay requiring more decisions/trade options and evidence expiry; rejects verified architecture under custom policy (exit `1`) |
| [`schema_invalid_assessment.json`](../examples/schema_invalid_assessment.json) | Assessment missing required fields; decode error (exit `4`) |
| [`schema_invalid_trade_study.json`](../examples/schema_invalid_trade_study.json) | Trade study missing required `architecture`; decode error (exit `4`) |
| [`schema_invalid_variant.json`](../examples/schema_invalid_variant.json) | Variant missing required `architecture`; decode error (exit `4`) |

Additional generated tests in `check_schemas.py` cover schemas, baseline write
and apply, rule/subject/expiry waiver matching, evidence binding, stale and
partial observations, malformed/unreadable/usage error codes, stdin, flag order,
pretty/SARIF/JUnit output, init, help/version, `show-policy`, and `explain`.

## 4. Runtime reconciliation

`Architecture/Semantics/Runtime.lean` defines policy-aware reconciliation.
`RuntimeObservation` has required `component`, `unit`, `artifactVersion`, and
optional `environment`, `collectedAt`, `source`, `digest`.
`ComponentArtifact` declares per-component deployed expectations
(`component`, `version`, optional `digest`).

`runtimeIssuesFor A now maxAge requireProvenance observations` returns
`RuntimeIssue` values:

- `unknownComponent`, `unknownUnit`, `unplacedObservation`
- `versionMismatch` against per-component `ComponentArtifact.version`, falling
  back to `modelVersion`
- `digestMismatch` when a component digest is expected
- `environmentMismatch` when an observation declares an environment that
  differs from the unit's declared environment
- `duplicateObservation`, `conflictingObservation` for repeated component/unit
  observations with differing versions/digests
- `missingPlacement` for every declared placement not observed
- `missingComponent` for placed-less declared components with no observation
- `missingObservationSource`, `missingObservationTimestamp`,
  `futureObservation`, `staleObservation` when provenance/freshness checks are
  enabled

`runtimeReconciliationReportWith P now maxAge requireProvenance A observations`
sets `gateAccepted` from `gateReport P A`, includes `policyViolations`, and sets
`clean := gateAccepted && issues.isEmpty`. The CLI passes trusted `--as-of` as
`now`, the selected `--max-observation-age`, and enables provenance checks.
Observations are trusted caller input, not authenticated telemetry. Example
facts are in `Architecture.Examples.Runtime`.

## 5. Validation entry points and checked wrappers

`Architecture/Semantics/Validation.lean` defines:

```lean
inductive ValidationProblem where
  | kernelAxiom (ax : KernelAxiom)
  | duplicateEntity (sort : EntitySort) (id : Id)
  | danglingReference (sort : EntitySort) (id : Id)
  | invalidConstraint (code : ConstraintCode) (subject : Id)
```

`EntitySort` enumerates validated sorts: `principal`, `module_`, `layer`,
`moduleLayer`, `portContract`, `environment`, `environmentUnit`,
`failureDomain`, `unitDomain`, `replicaPolicy`, `separationRequirement`,
`trustZone`, `componentZone`, `storeClassification`, `componentClearance`,
`zoneGateway`, `scenarioThreshold`, `evidenceSource`, `assessment`,
`decisionRecord`, `decisionLink`, `lifecycle`, `migration`, `waiver`, `option`,
`goalWeight`, `weightedOption`, and `variant`. `ConstraintCode` enumerates
`selfSeparation`, `selfMigration`, `unknownDecisionTarget`,
`duplicateGoalSatisfaction`, `duplicateScore`, `invalidScoreInterval`,
`variantSatisfactionMismatch`, and `invalidProvenance`.

```lean
def architectureValidationProblems (A : Architecture) : List ValidationProblem
def architectureValid (A : Architecture) : Bool
structure CheckedArchitecture where
  value : Architecture
  valid : architectureValidationProblems value = []
def checkArchitecture (A : Architecture) :
    Except (List ValidationProblem) CheckedArchitecture
```

`tradeStudyProblems` adds architecture problems and constructors including
`.duplicateOption`, `.unknownSatisfiedGoal`, `.duplicateSatisfiedGoal`,
`.chosenNotFound`, `.duplicateGoalWeight`, `.unknownWeightedGoal`,
`.duplicateWeightedOption`, `.unknownWeightedOption`, `.unknownScoreGoal`,
`.invalidScoreInterval`, `.duplicateVariant`, `.unknownVariant`,
`.missingVariant`, `.variantArchitecture`, `.variantSatisfactionMismatch`,
`.invalidConstraint`, and policy-only `.optionCoverageShortfall`.

Theorems: `architectureValid_eq_true_iff`, `checkArchitecture_ok_iff`,
`checkArchitecture_ok_sound`, `checkedArchitecture_kernelOk`,
`tradeStudyWellFormed_eq_true_iff`, `checkTradeStudy_ok_iff`,
`checkTradeStudy_ok_sound`, `gateReport_accepted_iff`, and
`tradeStudyGateReport_accepted_iff`.

## 6. Policy profiles, custom policies, waivers, and baselines

`PolicyProfile` (`Architecture/Semantics/Policy.lean`) has these fields:

| Field | Default | `minimal` | `standard` | `strict` |
|---|---|---|---|---|
| `requireOwnerPrincipals` | `true` | `false` | `true` | `true` |
| `requireDecisionRecords` | `false` | `false` | `true` | `true` |
| `requireDecisionLinks` | `false` | `false` | `true` | `true` |
| `requireNoCrossOwnerReads` | `false` | `false` | `false` | `true` |
| `requireModulePolicy` | `false` | `false` | `true` | `true` |
| `forbidSelfConnectors` | `false` | `false` | `false` | `true` |
| `requireConnectorContracts` | `false` | `false` | `false` | `true` |
| `requireDeploymentDomains` | `false` | `false` | `false` | `true` |
| `requireSecurityPolicy` | `false` | `false` | `false` | `true` |
| `requireQuantitativeTargets` | `false` | `false` | `false` | `true` |
| `rejectExpiredWaivers` | `true` | `false` | `true` | `true` |
| `rejectRetiredInUse` | `true` | `false` | `true` | `true` |
| `rejectDeprecatedWithoutReplacement` | `false` | `false` | `false` | `true` |
| `rejectIncompleteMigrations` | `false` | `false` | `false` | `true` |
| `requireOptionVariants` | `false` | `false` | `false` | `true` |
| `requireModuleCoverage` | `false` | `false` | `false` | `true` |
| `requireLifecycleCoverage` | `false` | `false` | `false` | `true` |
| `requireEvidenceExpiry` | `false` | `false` | `false` | `true` |
| `requireEvidenceBinding` | `false` | `false` | `false` | `true` |
| `minComponents` | `0` | `0` | `1` | `1` |
| `minGoals` | `0` | `0` | `1` | `1` |
| `minScenarios` | `0` | `0` | `1` | `1` |
| `minDecisions` | `0` | `0` | `0` | `1` |
| `minTradeOptions` | `0` | `0` | `0` | `2` |

Custom policy files are partial JSON objects overlaid on
`PolicyProfile.standard`; `show-policy` prints a resolved profile.

Policy rules wire previously descriptive fields:

- `DecisionRecord.status` — only `.accepted` records discharge a decision.
- `ScenarioThreshold.unit` — strict evidence must include matching
  `observedUnit`; missing or mismatched units are `ThresholdIssue` findings.
- `TrustZone.trustLevel` — cross-zone connectors that lower trust are
  unauthorized even with an otherwise approved gateway.
- `ZoneGateway.approver` / `expiresAt` — approval requires a declared principal
  approver and unexpired `A.asOf <= expiresAt`.
- `Environment.kind` — production environments must have a unit assigned to a
  failure domain.
- `Waiver.subject` / `rule` / `expiresAt` — matching is real and time-bounded.

Raw policy violations are filtered by active waivers into
`policyViolations`; suppressed findings appear in `waivedPolicyViolations`.
A baseline stores SHA-256 fingerprints of current validation, policy, and goal
findings. `--baseline` accepts only exact existing fingerprints; new findings
fail. Kernel violations cannot be baselined. `--write-baseline` writes the
baseline and reports with it applied. `policyViolations` has a theorem
connection through `gateReport_accepted_iff`; waiver/baseline CLI behavior is
tested executably.

## 7. Limits

- Evidence binding fields, approver IDs, and signatures are declared/checked
  metadata. The CLI does not verify cryptographic signatures or artifact
  contents; use an external attestation verifier if signatures must be trusted.
- Custom policy files cannot introduce new predicates without Lean changes.
- Baselines apply to validation, policy, and goal findings; kernel violations
  remain blocking.
- Trade-study gates evaluate trade-study problems and variant/option coverage;
  they do not apply every architecture-layer policy predicate to the embedded
  architecture.
- Source-code extraction, IaC/OpenAPI/C4/Backstage importers, and runtime
  telemetry authentication remain outside this library.
- `Environment.kind` is used only for production failure-domain coverage;
  further environment-specific rules require new predicates.
