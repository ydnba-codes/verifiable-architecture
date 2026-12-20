# JSON, CLI, and Policy Profiles

This document specifies JSON encoding and defaulting, the `architecture-check`
CLI, runtime reconciliation, validation entry points, and policy profiles.
Evidence and trade semantics are in [Evidence, Alignment, and Trade-offs](04-evidence-and-tradeoffs.md);
the complete symbol list is in [API Reference](07-api-reference.md); adding
new fields, checks, policies, or axioms is covered in
[Extending the Library](08-extending.md).
## 1. JSON encoding and schemas

All carrier types derive `ToJson` and `FromJson` in
`Architecture/Kernel/Syntax.lean`; trade-study types derive them in
`Architecture/Semantics/Tradeoffs.lean`. Enum values use Lean constructor names
(for example `atMost`, `confidentialData`, `module_`). Encoding has deterministic
derived object-key order and ignores unknown extra fields on decode.
`Architecture.IO.Json` provides `encodeJson` (`(toJson value).compress`),
`encodeArchitecture`, `encodeTradeStudy`, `encodeArchitectureReport`, and
`encodeTradeStudyReport`.

Parsing layers default merging over the derived codec:

- `mergeJsonFuel` recursively fills missing object fields from a default;
  non-object values come from the user value.
- `mergeArchitectureDefaults userJson` merges `toJson ({} : Architecture)` into
  the input and applies `normalizeArchitectureFields`. Omitted top-level
  `Architecture` fields are filled with defaults; nested architecture objects in
  a trade study and variants receive the same defaults when present.
- `defaultAssessmentJson` templates only optional `expiresAt` and `observed`
  (both `null`); `defaultLifecycleJson` templates only optional `replacedBy`.
  Required assessment fields (`scenario`, `verdict`, `source`,
  `artifactVersion`, `recordedAt`) are never synthesized.
- `defaultTradeStudyJson` supplies `options`, `chosen`, `goalWeights`,
  `weightedOptions`, and `variants`, and omits `architecture`.
  `parseTradeStudyJson` rejects a non-object or input lacking `architecture`.
  `mergeTradeStudyDefaults` fills omitted optional trade-study fields, applies
  `mergeArchitectureDefaults` to the present `architecture`, and applies
  `normalizeVariantElement` to variant elements.
- `normalizeVariantElement` normalizes only a present `architecture` field of a
  variant element; it never synthesizes `optionId` or `architecture`. Missing
  variant `optionId` or `architecture` is a decode error.

Required-field omissions are decode errors: missing assessment
`artifactVersion` or `recordedAt`, missing `TradeStudy.architecture`, and
missing variant `optionId` or `architecture` fail `FromJson` and cause CLI exit
`2`. Parsing entry points are `parseArchitectureJson : String → Except String
Architecture`, `parseTradeStudyJson : String → Except String TradeStudy`, and
`parseRuntimeObservationsJson : String → Except String (List RuntimeObservation)`.

Schemas are documentation and tooling; the authoritative checks are Lean
validation and policy predicates and the CLI gate report. Schema files keep
`additionalProperties: true` to match the decoder's tolerance of extra fields:

| File | Contents |
|---|---|
| [`schema/architecture.schema.json`](../schema/architecture.schema.json) | `Architecture` fields, entity definitions, `RuntimeObservation` |
| [`schema/trade-study.schema.json`](../schema/trade-study.schema.json) | `TradeStudy` with required `architecture`, option, weight, score, and variant definitions |
| [`schema/README.md`](../schema/README.md) | Schema conventions, defaulting rules, required fields, enum spellings |
## 2. CLI

`CheckMain.lean` builds the `architecture-check` executable:

```text
architecture-check validate-architecture FILE [--minimal|--standard|--strict|--profile NAME]
architecture-check validate-trade FILE [--minimal|--standard|--strict|--profile NAME]
architecture-check reconcile-architecture FILE OBSERVATIONS_FILE
```

The default profile is `standard`; `--profile NAME` accepts `minimal`,
`standard`, or `strict`. `validate-architecture` prints the encoded
`ArchitectureGateReport` and exits `0` when `accepted`, `1` otherwise;
`validate-trade` prints the encoded `TradeStudyGateReport` with the same
convention; `reconcile-architecture` prints the encoded
`RuntimeReconciliationReport` and exits `0` when `clean`, `1` otherwise.

| Exit | Meaning |
|---|---|
| `0` | Accepted (`validate-*`) or clean (`reconcile-architecture`) |
| `1` | Rejected (`validate-*`) or drift/invalid architecture (`reconcile-architecture`) |
| `2` | Usage error, unknown profile, unreadable file, malformed JSON, or decode failure |

On exit `2` the CLI prints `{"accepted": false, "error": "..."}`; usage errors
also print the usage line to stderr. `ArchitectureGateReport` fields are
`profile`, `architectureValid`, `kernelOk`, `aligned`, `archOk`,
`validationProblems`, `diagnosticIssues`, `invalidAssessments`,
`policyViolations`, and `accepted`. `TradeStudyGateReport` fields are
`profile`, `problems`, `wellFormed`, `report`, `weightedFrontier`,
`weightedChosenDominatedBy`, and `accepted`; `wellFormed` means the combined
base-plus-policy problem list is empty. `RuntimeReconciliationReport` fields
are `architectureValid`, `issues`, and `clean`.
## 3. Fixtures

`scripts/verify.sh` exercises the `examples/` fixtures for acceptance,
rejection, reconciliation, and read/parse/decode errors:

| Fixture | Purpose and exercised behavior |
|---|---|
| [`verified_architecture.json`](../examples/verified_architecture.json) | Complete strict-policy architecture; `validate-architecture --strict` accepts (exit `0`) |
| [`invalid_architecture.json`](../examples/invalid_architecture.json) | Non-owner write/read causes kernel violation and diagnostics; rejects (exit `1`) |
| [`minimal_architecture.json`](../examples/minimal_architecture.json) | Minimal carrier with omitted defaulted fields; accepts under `--minimal` (exit `0`) |
| [`verified_trade_study.json`](../examples/verified_trade_study.json) | Two options with matching variant architectures; `validate-trade --strict` accepts (exit `0`) |
| [`minimal_trade_study.json`](../examples/minimal_trade_study.json) | Trade study without variants; default `validate-trade` accepts (exit `0`) |
| [`duplicate_option_trade_study.json`](../examples/duplicate_option_trade_study.json) | Duplicate option ID `"dup"`; rejected with `duplicateOption` (exit `1`) |
| [`malformed.json`](../examples/malformed.json) | Invalid JSON syntax; error object (exit `2`) |
| [`runtime_observations.json`](../examples/runtime_observations.json) | Matching observations; reconciliation clean (exit `0`) |
| [`runtime_observations_drifted.json`](../examples/runtime_observations_drifted.json) | Unknown unit and version mismatch; reconciliation not clean (exit `1`) |
| [`schema_invalid_assessment.json`](../examples/schema_invalid_assessment.json) | Assessment missing required `artifactVersion`/`recordedAt`; decode error (exit `2`) |
| [`schema_invalid_trade_study.json`](../examples/schema_invalid_trade_study.json) | Trade study missing required `architecture`; decode error (exit `2`) |
| [`schema_invalid_variant.json`](../examples/schema_invalid_variant.json) | Variant missing required `architecture`; decode error (exit `2`) |
## 4. Runtime reconciliation

`Architecture/Semantics/Runtime.lean` defines runtime reconciliation separately
from `Governance.lean`. `RuntimeObservation` (in `Syntax.lean`) has `component`,
`unit`, and `artifactVersion`. `runtimeIssues A observations` returns
`RuntimeIssue` values `unknownComponent`, `unknownUnit`, `unplacedObservation`,
`versionMismatch` (`expected A.modelVersion`, `actual obs.artifactVersion`),
and `missingComponent`. Each observation yields at most one issue, prioritizing
unknown component, unknown unit, unplaced component/unit pair, then version
mismatch. `missingComponent` is appended last for each declared component
absent from the observations.

`RuntimeReconciliationReport` has fields `architectureValid : Bool`,
`issues : List RuntimeIssue`, and `clean : Bool`.
`runtimeReconciliationReport A observations` sets `architectureValid :=
architectureValid A`, `issues := runtimeIssues A observations`, and
`clean := architectureValid A && issues.isEmpty`. Observations are trusted
input, not authenticated telemetry, and reconciliation is not part of
`PolicyProfile` or `gateReport`; it is exposed through this report and the
`reconcile-architecture` command. Example facts are in
`Architecture.Examples.Runtime`.
## 5. Validation entry points and checked wrappers

`Architecture/Semantics/Validation.lean` defines:

```lean
inductive ValidationProblem where
  | kernelAxiom (ax : KernelAxiom)
  | duplicateEntity (sort : EntitySort) (id : Id)
  | danglingReference (sort : EntitySort) (id : Id)
  | invalidConstraint (code : ConstraintCode) (subject : Id)
```

`EntitySort` enumerates validated entity sorts: `principal`, `module_`,
`layer`, `moduleLayer`, `portContract`, `environment`, `environmentUnit`,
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

`architectureValidationProblems` includes kernel violations as `.kernelAxiom`,
duplicate entity IDs, dangling references, and constraint codes including
invalid assessment provenance (`.invalidConstraint .invalidProvenance
a.scenario`). `tradeStudyProblems` adds architecture problems and these
`TradeStudyProblem` constructors: `.architecture (problem)`,
`.duplicateOption (id)`, `.unknownSatisfiedGoal (optionId) (goal)`,
`.duplicateSatisfiedGoal (optionId) (goal)`, `.chosenNotFound (id)`,
`.duplicateGoalWeight (goal)`, `.unknownWeightedGoal (goal)`,
`.duplicateWeightedOption (optionId)`, `.unknownWeightedOption (optionId)`,
`.unknownScoreGoal (optionId) (goal)`, `.invalidScoreInterval (optionId)
(goal)`, `.duplicateVariant (optionId)`, `.unknownVariant (optionId)`,
`.missingVariant (optionId)`, `.variantArchitecture (optionId) (problem)`,
`.variantSatisfactionMismatch (optionId) (goal)`, `.invalidConstraint (code)
(subject)`, and policy-only `.optionCoverageShortfall (required) (actual)`.
`tradeStudyWellFormed S` is `(tradeStudyProblems S).isEmpty`;
`TradeStudyWellFormed S` is its propositional wrapper. `CheckedTradeStudy` and
`checkTradeStudy` carry `valid : tradeStudyProblems value = []`.

| Theorem | Statement |
|---|---|
| `architectureValid_eq_true_iff` | `architectureValid A = true ↔ architectureValidationProblems A = []` |
| `checkArchitecture_ok_iff` | `(∃ c, checkArchitecture A = .ok c) ↔ architectureValid A = true` |
| `checkArchitecture_ok_sound` | `checkArchitecture A = .ok c → c.value = A ∧ architectureValidationProblems A = []` |
| `checkedArchitecture_kernelOk` | Every `CheckedArchitecture` has `kernelOk c.value = true` |
| `tradeStudyWellFormed_eq_true_iff` | `tradeStudyWellFormed S = true ↔ tradeStudyProblems S = []` |
| `checkTradeStudy_ok_iff` | `(∃ c, checkTradeStudy S = .ok c) ↔ TradeStudyWellFormed S` |
| `checkTradeStudy_ok_sound` | `checkTradeStudy S = .ok c → c.value = S ∧ tradeStudyProblems S = []` |
| `gateReport_accepted_iff` | `(gateReport P A).accepted = true ↔ architectureValid A = true ∧ archOk A = true ∧ policyViolations P A = []` |
| `tradeStudyGateReport_accepted_iff` | `(tradeStudyGateReport P S).accepted = true ↔ tradeStudyProblems S = [] ∧ tradeStudyPolicyProblems P S = []` |

`archOk A` remains `kernelOk A && allGoalsSatisfied A` under provenance-valid
evidence; gate acceptance additionally requires validation and an empty policy
list.
## 6. Policy profiles

`PolicyProfile` (`Architecture/Semantics/Policy.lean`) selects checks and
coverage minimums:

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
| `minComponents` | `0` | `0` | `1` | `1` |
| `minGoals` | `0` | `0` | `1` | `1` |
| `minScenarios` | `0` | `0` | `1` | `1` |
| `minDecisions` | `0` | `0` | `0` | `1` |
| `minTradeOptions` | `0` | `0` | `0` | `2` |

`policyViolations P A` returns only violations for enabled flags plus
architecture coverage checks. `coverageCheck metric required actual` emits a
`PolicyViolation.coverageShortfall` when `actual < required`;
`architectureCoverageViolations` checks `minComponents`, `minGoals`,
`minScenarios`, and `minDecisions`. Strict profile requirements apply as
follows:

| Flag / coverage | Violations and counts |
|---|---|
| `requireOwnerPrincipals` | `ownerNotPrincipal` for component, goal, and decision owners lacking a declared principal (store owners excluded) |
| `requireDecisionRecords`, `requireDecisionLinks` | `missingDecisionRecord`, `missingDecisionLink` |
| `requireNoCrossOwnerReads` | `crossOwnerReadIssue` from `crossOwnerReads` |
| `rejectExpiredWaivers`, `rejectRetiredInUse`, `rejectDeprecatedWithoutReplacement`, `rejectIncompleteMigrations` | `expiredWaiver` when `expiresAt < asOf`, `retiredComponentInUse` when retired and placed, `deprecatedWithoutReplacement` when `replacedBy = none`, `incompleteMigration` for planned/in-progress migrations |
| `requireModulePolicy`, `requireModuleCoverage` | `layerViolation`, `dependencyCycle`; `modules >= 1` |
| `forbidSelfConnectors` | `selfConnector` from `selfConnectors` (kernel permits self-connectors) |
| `requireConnectorContracts` | `missingPortContract`, `incompatiblePortContract` (equal name/major, client minor no newer than server) |
| `requireDeploymentDomains` | `replicaDeficit`, `separationViolation`, `unitMissingEnvironment`, `unitMissingFailureDomain`; coverage `replicaPolicies >= components` |
| `requireSecurityPolicy` | `dataAccessViolation`, `unauthorizedCrossZone`; coverage `componentZones >= components`, `componentClearances >= components`, `storeClassifications >= stores` |
| `requireQuantitativeTargets` | `thresholdIssue` from `quantitativeIssues`; coverage `scenarioThresholds >= scenarios` |
| `requireLifecycleCoverage` | coverage `lifecycle >= components` |
| `requireOptionVariants` | `variantCoverageProblems`: when `variants = []`, one `missingVariant` per option |
| `minTradeOptions` | `optionCoverageProblems`: `optionCoverageShortfall` when `options.length < minTradeOptions` |

Checks tied to absent optional elements remain conditional: for example, no
connectors means no contract violation, and absent security metadata passes the
local security predicates vacuously. Strict profile adds explicit metadata
coverage for security assignments, scenario thresholds, at least one module,
lifecycle records, and replica policies, along with `minComponents`,
`minGoals`, `minScenarios`, `minDecisions = 1`, and `minTradeOptions = 2`.
`tradeStudyPolicyProblems P S` is `variantCoverageProblems P S ++
optionCoverageProblems P S`; `tradeStudyGateReport P S` combines
`tradeStudyProblems S` with those policy problems. See
[Coverage](05-coverage.md) for the domain checklist.
## 7. Limits

- **Trusted input.** Parsed JSON, architectures, evidence assessments, and
  runtime observations come from an external caller. Provenance filtering
  checks declared metadata only; observations are not authenticated telemetry,
  and reconciliation is not a policy gate.
- **No JSON roundtrip theorem.** Parsing and encoding use derived codecs plus
  explicit default merging. Defaults fill omitted object fields and the
  optional fields of `Assessment`/`LifecycleRecord`; required fields are never
  invented, and unknown extra fields are ignored. Schemas are tooling aids,
  not verified parsers.
- **Validation and policy are explicit.** `archOk` remains kernel
  well-formedness plus alignment under provenance-valid evidence. Acceptance
  additionally requires an empty validation problem list and policy list;
  strict coverage requires metadata to be declared rather than omitted.
- **Reflection scope.** Entry-point and gate theorems above are proved. Domain
  predicates in modules, contracts, deployment, security, quantitative,
  governance, runtime, and weighted modules are decidable and `decide`-tested,
  but not every predicate has a general `iff` theorem. See
  [Soundness and Limits](03-soundness-and-limits.md).
