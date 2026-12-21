# API Reference

This page is a map of the Lean library. It is meant for someone who has read the introduction and now wants to find a definition, call a function, or look up a theorem name.

Everything lives in the `Architecture` namespace unless a submodule says otherwise. The root module `Architecture` imports the whole library, including examples and JSON support. In a Lean file, `import Architecture` and `open Architecture` are enough to reach the public API.

## The kernel

`Architecture.Kernel.Syntax` defines identifiers, entity types, and the `Architecture` carrier. An identifier is a `String`. The carrier fields all have defaults, so an empty record is valid Lean data. The important groups are components and owners, ports and connectors, stores and data access, deployment units and placements, goals and scenarios, fitness functions and assessments, decisions and owners, and optional lists for principals, modules, contracts, deployment domains, security, thresholds, governance, and artifacts.

`Architecture.Kernel.Axioms` defines `KernelAxiom`, `checkAxiom`, `Holds`, `WellFormed`, `kernelOk`, `kernelViolations`, and the reflection lemmas. The main theorem for callers is `kernelOk_eq_true_iff`. The two membership lemmas, `mem_kernelViolations` and `kernelViolations_eq_nil_iff`, relate the violation list to the proposition.

`Architecture.Kernel.Witness` defines `baseArchitecture`. `Architecture.Kernel.Consistency` proves `kernel_consistent` and `kernel_consistent_no_violations`. `Architecture.Kernel.Independence` defines `Independent`, `isIndependenceWitness`, the per-axiom independence theorems, `kernel_independent`, and `removing_any_axiom_enlarges_models`.

## Evidence and diagnostics

`Architecture.Semantics.Evidence` holds the evidence functions: `evidenceSourceDeclared`, `assessmentFresh`, `assessmentProvenanceValid`, `invalidAssessments`, `scenarioAssessments`, `hasPass`, `hasFail`, `evidenceConflict`, `scenarioSatisfied`, and `scenarioUnverified`. For goals it defines `goalStatus`, `goalSatisfied`, `goalViolated`, `goalUnverified`, `goalMisaligned`, `allGoalsSatisfied`, `misalignedGoals`, `violatedGoals`, and `unverifiedGoals`. The proposition wrappers are `ScenarioSatisfied`, `EvidenceConflict`, `GoalSatisfied`, `GoalViolated`, `GoalUnverified`, `GoalMisaligned`, `Aligned`, and `PrebuildReady`.

Useful theorems include `mem_invalidAssessments_iff`, `scenarioSatisfied_iff`, `scenarioUnverified_iff`, `evidenceConflict_iff`, the goal-status reflection theorems, and the membership lemmas for the goal lists.

`Architecture.Semantics.Diagnostics` defines `Issue` with five constructors: `axiomViolation`, `evidenceConflict`, `goalViolated`, `goalUnverified`, and `crossOwnerRead`. `diagnosticIssues` builds the issue list. `IssueHolds` gives the propositional meaning of each issue. `archOk` is `kernelOk && allGoalsSatisfied`. The main results are `diagnosticIssues_sound`, the reporting completeness lemmas, `archOk_eq_true_iff`, `clean_implies_wellFormed_and_aligned`, `wellFormed_and_aligned_implies_archOk`, and `prebuildReady_of_compact`.

## Validation and checked inputs

`Architecture.Semantics.Validation` defines `ValidationProblem` with constructors `kernelAxiom`, `duplicateEntity`, `danglingReference`, and `invalidConstraint`. `architectureValidationProblems` collects all structural problems, and `architectureValid` checks for an empty list. `CheckedArchitecture` is a wrapper whose `valid` field proves the list is empty, and `checkArchitecture` produces either that wrapper or the problem list.

The theorem names are `architectureValid_eq_true_iff`, `checkArchitecture_ok_iff`, `checkArchitecture_ok_sound`, and `checkedArchitecture_kernelOk`. `Architecture.Specs.Validation` provides `DuplicateEntitySpec`, `DanglingReferenceSpec`, `InvalidConstraintSpec`, and `ValidationProblemSpec`, with `mem_architectureValidationProblems_iff`, `architectureValidationProblems_eq_nil_iff`, and `architectureValid_eq_true_iff_spec`. The trade-study side defines `TradeStudyProblem`, `tradeStudyProblems`, `tradeStudyWellFormed`, `CheckedTradeStudy`, and `checkTradeStudy`, with `tradeStudyWellFormed_eq_true_iff`, `checkTradeStudy_ok_iff`, and `checkTradeStudy_ok_sound`. `TradeStudyProblemSpec`, `VariantProblemSpec`, `VariantMismatchSpec`, `mem_tradeStudyProblems_iff`, `tradeStudyProblems_eq_nil_iff`, and `tradeStudyWellFormed_eq_true_iff_spec` specify problem membership and well-formedness.

## Domains and policies

`Architecture.Semantics.Modules` defines `layerViolations`, `cyclicModules`, and `modulePolicyOk`. `Architecture.Semantics.Contracts` defines `contractsCompatible`, `missingContractConnectors`, `incompatibleContractConnectors`, and `contractsOk`.

`Architecture.Semantics.Deployment` defines `replicaDeficits`, `separationViolations`, `unitsMissingEnvironment`, `unitsMissingFailureDomain`, `productionEnvironmentIssues`, and `deploymentPolicyOk`. `Architecture.Semantics.Security` defines `dataAccessViolations`, `gatewayApproved`, `connectorTrustDowngrade`, `unauthorizedCrossZoneConnectors`, and `securityPolicyOk`.

`Architecture.Semantics.Quantitative` defines `thresholdMet`, `quantitativeIssues`, and `quantitativeOk`. `ThresholdIssue` has constructors for missing observations, missing measured values, missing units, unit mismatches, and threshold violations.

`Architecture.Semantics.Governance` defines `ownerPrincipalViolations`, `missingDecisionRecords`, `missingDecisionLinks`, `expiredWaivers`, `retiredComponentsInUse`, `deprecatedWithoutReplacement`, `incompleteMigrations`, and `governancePolicyOk`. `missingDecisionRecords` accepts only an accepted decision record.

`Architecture.Semantics.Policy` defines `PolicyProfile`, the presets `PolicyProfile.minimal`, `PolicyProfile.standard`, and `PolicyProfile.strict`, and the `PolicyViolation` type. It also defines `rawPolicyViolations`, `policyViolations`, `waivedPolicyViolations`, `waiverApplies`, `coverageCheck`, `architectureCoverageViolations`, `gateReport`, `tradeStudyPolicyProblems`, and `tradeStudyGateReport`.

`ArchitectureGateReport` is the main architecture report type. Its fields are `profile`, `architectureValid`, `kernelOk`, `aligned`, `archOk`, `validationProblems`, `diagnosticIssues`, `invalidAssessments`, `policyViolations`, `waivedPolicyViolations`, and `accepted`. The executable membership theorem is `gateReport_accepted_iff`. `Architecture.Specs.Policy` adds `RawPolicyViolationSpec`, `WaiverAppliesSpec`, `UnwaivedPolicyViolationSpec`, `WaivedPolicyViolationSpec`, `CoverageShortfallAt`, `SelfConnectorSpec`, and `GateAcceptedSpec`. The theorems `mem_rawPolicyViolations_iff`, `waiverApplies_eq_true_iff`, `mem_policyViolations_iff`, `mem_waivedPolicyViolations_iff`, and `gateReport_accepted_iff_spec` connect the executable findings, waivers, and acceptance flag to those specifications. The trade-study report has the parallel theorem `tradeStudyGateReport_accepted_iff`, and `TradeStudyPolicyProblemSpec`, `mem_tradeStudyPolicyProblems_iff`, and `tradeStudyGateReport_accepted_iff_spec` specify its policy problems and acceptance. `RuntimeReportCleanSpec` and `runtimeReconciliationReportWith_clean_eq_true_iff` specify reconciliation report cleanliness.

## Trade studies and runtime

`Architecture.Semantics.Tradeoffs` defines `DesignOption`, `GoalWeight`, `PartialScore`, `WeightedOption`, `OptionVariant`, and `TradeStudy`. It provides `optionById`, `chosenOption`, `optionSatisfies`, `goalsSatisfied`, `optionFullyAligned`, `optionRequiredAligned`, `optionCriticalAligned`, the chosen-option variants of those checks, `achievable`, `compatible`, `infeasibleGoal`, `forcedTradeoff`, `dominates`, `sacrificedGoals`, and `chosenDominatedBy`.

`Architecture.Semantics.Weighted` defines `goalWeightFor`, `weightedOptionFor`, `partialScoreFor`, `utilityLower`, `utilityUpper`, `robustlyDominates`, `weightedChosenDominatedBy`, and `weightedFrontier`. `Architecture.Semantics.TradeReport` defines `analyzeTradeStudy` and the `TradeReport` type.

`Architecture.Semantics.Runtime` defines the `RuntimeIssue` type, `expectedArtifactVersion`, `expectedArtifactDigest`, `runtimeIssuesFor`, `runtimeIssues`, `RuntimeReconciliationReport`, `runtimeReconciliationReportWith`, and `runtimeReconciliationReport`. `Architecture.Specs.Runtime` adds the independent issue specifications and reflection theorems such as `mem_runtimeIssuesFor_iff`. `Architecture.Specs.Modules` specifies layer lookups, layer violations, bounded reachability, and cycle policy, including `mem_layerViolations_iff`, `hasDependencyCycleFrom_iff_cycle`, and `modulePolicyOk_eq_true_iff_of_declared`.

## JSON and hashing

`Architecture.IO.Json` is the boundary between Lean values and JSON text. It provides strict validators, default templates, and the parsers: `parseArchitectureJsonWith`, `parseArchitectureJson`, `parseTradeStudyJsonWith`, `parseTradeStudyJson`, `parsePolicyJsonWith`, `parsePolicyJson`, `parseRuntimeObservationsJsonWith`, `parseRuntimeObservationsJson`, `parseBaselineJsonWith`, and `parseBaselineJson`.

The encoders are `encodeJson`, `encodeArchitecture`, `encodeTradeStudy`, `encodePolicyProfile`, `encodeArchitectureReport`, `encodeTradeStudyReport`, and `encodeBaselineFile`. `Architecture.IO.Sha256` provides `sha256Hex`. The CLI uses it for the input, model, and policy hashes and for baseline fingerprints.

## CLI and examples

`CheckMain.lean` defines the executable `architecture-check`. The command reference, options, exit codes, and report envelopes are in [JSON, CLI, and Policy](06-json-cli-policy.md). The built binary is available through `lake exe architecture-check`.

`Main.lean` defines `architecture-demo`. It prints kernel, diagnostics, evidence, validation, trade-study, and gate results for the example models.

The `Architecture.Examples` namespace contains small models and proofs. `Valid` covers the reference model. `Issues` covers shared database access, contradictory evidence, and misaligned goals. `Tradeoffs` covers aligned, overconstrained, dominated, and infeasible studies. `Validation` covers dangling references, duplicate options, stale evidence, and unknown goals. `Assurance` covers strict gates, variants, coverage, and policy examples. Subsystem examples live beside their modules under `Architecture.Examples.Modules`, `.Contracts`, `.Deployment`, `.Security`, `.Quantitative`, `.Governance`, `.Runtime`, and `.Weighted`.

## Running the checks

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build architecture-check
lake exe architecture-check validate-architecture examples/verified_architecture.json --strict --as-of 100
lake exe architecture-check validate-trade examples/verified_trade_study.json --strict --as-of 100
lake exe architecture-check reconcile-architecture examples/verified_architecture.json examples/runtime_observations.json --strict --as-of 100
./scripts/verify.sh
```

`scripts/verify.sh` runs the forbidden-shortcut scan, extension invariants, documentation link check, build, sorry-warning gate, axiom audit, demo, `scripts/check_schemas.py`, and CLI smoke tests. The Makefile exposes targets for the same steps.

## Proof boundary

The kernel, diagnostics, evidence, trade-study predicates, validation, policy, waivers, and gate acceptance have theorem support. The `Architecture.Specs` modules add independent specifications and reflection theorems for every semantic layer: evidence provenance, contracts, quantitative checks, governance, deployment, security, weighted analysis, runtime reconciliation and report cleanliness, module policy and bounded cycle completeness, architecture and trade-study validation problems, policy violations, waiver matching, and architecture and trade-study gate acceptance. JSON parsing, default merging, schema checks, CLI envelopes, and baseline application are tested at the boundary. The full explanation is in [Soundness and Limits](03-soundness-and-limits.md).
