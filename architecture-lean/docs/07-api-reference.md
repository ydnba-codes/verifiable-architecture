# API Reference

Names are in namespace `Architecture` unless noted. JSON and CLI behavior is specified in [JSON, CLI, and Policy](06-json-cli-policy.md).

## Module map

| Module | Contents |
|---|---|
| `Architecture.Kernel.Syntax` | Entity types, `Architecture`, JSON codecs |
| `Architecture.Kernel.Axioms` | `KernelAxiom`, predicates, `Holds`, `WellFormed`, reflection |
| `Architecture.Kernel.Witness` | `baseArchitecture` |
| `Architecture.Kernel.Consistency` | Consistency theorems |
| `Architecture.Kernel.Independence` | Witnesses and independence theorems |
| `Architecture.Semantics.Evidence` | Provenance, goal status, alignment |
| `Architecture.Semantics.Diagnostics` | `Issue`, `diagnosticIssues`, `archOk` |
| `Architecture.Semantics.Tradeoffs` | Options, trade studies, dominance |
| `Architecture.Semantics.TradeReport` | `TradeReport`, `analyzeTradeStudy` |
| `Architecture.Semantics.Validation` | Validation and trade-study problems, checked wrappers |
| `Architecture.Semantics.Modules` | Layer order and bounded cycles |
| `Architecture.Semantics.Contracts` | Port contract compatibility |
| `Architecture.Semantics.Deployment` | Environments, domains, replicas, separation |
| `Architecture.Semantics.Security` | Classifications, clearances, zones, gateways |
| `Architecture.Semantics.Quantitative` | Thresholds, values, units |
| `Architecture.Semantics.Governance` | Principals, decisions, waivers, lifecycle, migrations |
| `Architecture.Semantics.Runtime` | Runtime issues and reconciliation report |
| `Architecture.Semantics.Weighted` | Weighted intervals and dominance |
| `Architecture.Semantics.Policy` | Profiles, violations, waivers, gate reports |
| `Architecture.IO.Json` | Strict parsing, defaults, validation, encoders |
| `Architecture.IO.Sha256` | SHA-256 helper for report metadata |
| `Architecture.Examples.*` | Example facts and `decide` tests |

## Kernel

`Kernel/Syntax.lean` defines `Id`, entity types, and `Architecture`. Every `Architecture` field has a default. `Assessment` has required `scenario`, `verdict`, `source`, `artifactVersion`, `recordedAt` and optional `expiresAt`, `observed`, `observedUnit`, `artifactDigest`, `commit`, `issuer`, `signature`. `ComponentArtifact` has `component`, `version`, optional `digest`. `RuntimeObservation` has `component`, `unit`, `artifactVersion` and optional `environment`, `collectedAt`, `source`, `digest`.

`Kernel/Axioms.lean` defines `KernelAxiom`, `checkAxiom`, `Holds`, `WellFormed`, `kernelOk`, `kernelViolations`, and reflection theorems. `Kernel/Consistency.lean` proves `kernel_consistent` and `kernel_consistent_no_violations`. `Kernel/Independence.lean` proves `kernel_independent`, `independent_<axiom>`, and `removing_any_axiom_enlarges_models`.

## Semantics

### Evidence

`evidenceSourceDeclared`, `assessmentFresh`, `assessmentProvenanceValid`, `invalidAssessments`, `scenarioAssessments`, `hasPass`, `hasFail`, `evidenceConflict`, `scenarioSatisfied`, `scenarioUnverified`, `goalStatus`, `goalSatisfied`, `goalViolated`, `goalUnverified`, `goalMisaligned`, `allGoalsSatisfied`, `misalignedGoals`, `violatedGoals`, `unverifiedGoals`.

Theorems include `mem_invalidAssessments_iff`, `scenarioSatisfied_iff`, `scenarioUnverified_iff`, `evidenceConflict_iff`, and goal status reflection theorems.

### Diagnostics

`Issue` constructors: `axiomViolation`, `evidenceConflict`, `goalViolated`, `goalUnverified`, `crossOwnerRead`. `diagnosticIssues`, `archOk`, `IssueHolds`, and reflection/membership theorems. `archOk A` is `kernelOk A && allGoalsSatisfied A`.

### Validation

`ValidationProblem`: `kernelAxiom`, `duplicateEntity`, `danglingReference`, `invalidConstraint`. `architectureValidationProblems`, `architectureValid`, `CheckedArchitecture`, `checkArchitecture`.

`TradeStudyProblem`: `architecture`, `duplicateOption`, `unknownSatisfiedGoal`, `duplicateSatisfiedGoal`, `chosenNotFound`, `duplicateGoalWeight`, `unknownWeightedGoal`, `duplicateWeightedOption`, `unknownWeightedOption`, `unknownScoreGoal`, `invalidScoreInterval`, `duplicateVariant`, `unknownVariant`, `missingVariant`, `variantArchitecture`, `variantSatisfactionMismatch`, `invalidConstraint`, `optionCoverageShortfall`.

`tradeStudyProblems`, `tradeStudyWellFormed`, `CheckedTradeStudy`, `checkTradeStudy`. Entry-point theorems: `architectureValid_eq_true_iff`, `checkArchitecture_ok_iff`, `checkArchitecture_ok_sound`, `checkedArchitecture_kernelOk`, `tradeStudyWellFormed_eq_true_iff`, `checkTradeStudy_ok_iff`, `checkTradeStudy_ok_sound`.

### Modules and contracts

`moduleLayerOf`, `layerRankOf`, `dependencyLayerViolation`, `layerViolations`, `expandModules`, `reachableWithin`, `hasDependencyCycleFrom`, `cyclicModules`, `modulePolicyOk`.

`portContractFor`, `contractsCompatible`, `missingContractConnectors`, `incompatibleContractConnectors`, `contractsOk`.

### Deployment

`environmentOfUnit`, `failureDomainOfUnit`, `placementsOf`, `distinctDomainsOfComponent`, `replicaDeficits`, `failureDomainDeclared`, `unitsShareFailureDomain`, `placementsViolateSeparation`, `separationViolated`, `separationViolations`, `unitsMissingEnvironment`, `unitsMissingFailureDomain`, `productionEnvironmentIssues`, `deploymentPolicyOk`.

### Security

`clearanceFor`, `classificationForStore`, `zoneOfComponent`, `dataAccessViolationFor`, `dataAccessViolations`, `portOwnerComponent`, `connectorClientComponent`, `connectorServerComponent`, `connectorOwner`, `connectorIsCrossZone`, `gatewayApproved`, `trustLevelOfComponent`, `connectorTrustDowngrade`, `unauthorizedCrossZoneConnectors`, `securityPolicyOk`.

`gatewayApproved` requires `approved = true`, a declared principal approver, and `expiresAt >= A.asOf`. Cross-zone connectors that lower trust are unauthorized.

### Quantitative

`thresholdFor`, `thresholdMet`, `quantitativeIssues`, `quantitativeOk`. `ThresholdIssue`: `missingObservation`, `missingMeasuredValue`, `missingMeasuredUnit`, `unitMismatch`, `thresholdViolation`.

### Governance

`principalDeclared`, `ownerPrincipalViolations`, `missingDecisionRecords` (requires `.accepted`), `missingDecisionLinks`, `expiredWaivers`, `retiredComponentsInUse`, `deprecatedWithoutReplacement`, `incompleteMigrations`, `governancePolicyOk`.

### Runtime

`RuntimeIssue`: `unknownComponent`, `unknownUnit`, `unplacedObservation`, `versionMismatch`, `digestMismatch`, `environmentMismatch`, `missingPlacement`, `missingComponent`, `duplicateObservation`, `conflictingObservation`, `missingObservationSource`, `missingObservationTimestamp`, `futureObservation`, `staleObservation`.

`expectedArtifactVersion`, `expectedArtifactDigest`, `runtimeIssuesFor`, `runtimeIssues`.

`RuntimeReconciliationReport` fields: `profile`, `architectureValid`, `gateAccepted`, `policyViolations`, `issues`, `clean`. `runtimeReconciliationReportWith P now maxAge requireProvenance A observations` sets `clean := gateAccepted && issues.isEmpty`.

### Trade studies and weighted analysis

`DesignOption`, `GoalWeight`, `PartialScore`, `WeightedOption`, `OptionVariant`, `TradeStudy`.

`optionById`, `chosenOption`, `optionSatisfies`, `criticalGoals`, `requiredGoals`, `goalsSatisfied`, `optionFullyAligned`, `optionRequiredAligned`, `optionCriticalAligned`, `chosenFullyAligned`, `chosenRequiredAligned`, `chosenCriticalAligned`, `sacrificedGoals`, `achievable`, `compatible`, `infeasibleGoal`, `forcedTradeoff`, `dominates`, `chosenDominatedBy`.

`goalWeightFor`, `weightedOptionFor`, `partialScoreFor`, `utilityLower`, `utilityUpper`, `robustlyDominates`, `weightedChosenDominatedBy`, `weightedFrontier`.

`analyzeTradeStudy` returns `TradeReport` with `chosen`, `hasChosenOption`, alignment flags, `chosenDominatedBy`, `sacrificedGoals`, `infeasibleGoals`, `forcedTradeoffs`, and `criticalConflicts`.

### Policy

`PolicyProfile` fields: all `require*`, `reject*`, `forbidSelfConnectors`, `minComponents`, `minGoals`, `minScenarios`, `minDecisions`, `minTradeOptions`. Presets: `PolicyProfile.minimal`, `.standard`, `.strict`.

`PolicyViolation` constructors include ownership, decisions, waivers, migrations, cross-owner reads, modules, contracts, deployment, production failure domains, security, gateways, thresholds, self-connectors, coverage, evidence expiry, and evidence binding.

`CoverageMetric`, `CoverageShortfall`, `coverageCheck`, `architectureCoverageViolations`, `policyViolationRule`, `policyViolationSubjects`, `waiverApplies`, `rawPolicyViolations`, `policyViolations`, `waivedPolicyViolations`, `policyViolations`, `gateReport`, `tradeStudyPolicyProblems`, `tradeStudyGateReport`.

`ArchitectureGateReport`: `profile`, `architectureValid`, `kernelOk`, `aligned`, `archOk`, `validationProblems`, `diagnosticIssues`, `invalidAssessments`, `policyViolations`, `waivedPolicyViolations`, `accepted`.

Theorems: `problemListOk_eq_true_iff`, `gateReport_accepted_iff`, `variantCoverageProblems_nil_iff`, `tradeStudyGateReport_accepted_iff`.

## JSON and SHA-256

`Json.lean`: `mergeJsonFuel`, default templates, `mergeArchitectureDefaults`, `mergeTradeStudyDefaults`, strict validators, `parseArchitectureJsonWith`, `parseTradeStudyJsonWith`, `parsePolicyJsonWith`, `parseRuntimeObservationsJsonWith`, `parseBaselineJsonWith`, `BaselineFile`, `encodeJson`, `encodeArchitecture`, `encodeTradeStudy`, `encodePolicyProfile`, `encodeArchitectureReport`, `encodeTradeStudyReport`, `encodeBaselineFile`.

`Sha256.lean`: `sha256Hex`. Tested against known vectors and used for `inputSha256`, `modelSha256`, `policySha256`, and baseline fingerprints.

## CLI

`CheckMain.lean` defines `main : List String → IO UInt32`, built as `architecture-check`:

```text
architecture-check validate-architecture FILE --as-of UNIX [options]
architecture-check validate-trade FILE --as-of UNIX [options]
architecture-check reconcile-architecture FILE OBSERVATIONS --as-of UNIX [options]
architecture-check show-policy [--minimal|--standard|--strict] [--output FILE]
architecture-check init [--output FILE]
architecture-check explain CODE
architecture-check --help | --version
```

Options, exit codes, and report envelopes are in [JSON, CLI, and Policy](06-json-cli-policy.md).

```bash
lake build architecture-check
lake exe architecture-demo
lake exe architecture-check validate-architecture examples/verified_architecture.json --strict --as-of 100
lake exe architecture-check validate-trade examples/verified_trade_study.json --strict --as-of 100
lake exe architecture-check reconcile-architecture examples/verified_architecture.json examples/runtime_observations.json --strict --as-of 100
lake env lean scripts/AxiomAudit.lean
./scripts/verify.sh
```

`scripts/verify.sh` runs forbidden-shortcut checks, extension invariants, doc link checks, build, axiom audit, demo, `scripts/check_schemas.py`, and CLI smoke tests. `Makefile` has `build`, `demo`, `cli`, `schema-check`, `audit`, `extension-check`, `verify`, `release-smoke`, and `clean`.

## Proof boundary

Proved: kernel reflection, evaluation/gate entry points, evidence and diagnostics reflection, trade predicate and report membership, validation and gate equivalence.

Decidable with tests but no full reflection: module, contract, deployment, security, quantitative, governance, weighted, and runtime layers. JSON parsing and CLI behavior have tests but no Lean proof.

See [Soundness and Limits](03-soundness-and-limits.md).
