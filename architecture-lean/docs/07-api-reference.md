# API Reference

This document maps the Lean modules, definitions, structures, and theorems of
the library. Names are in namespace `Architecture` unless noted. Examples are
in `Architecture.Examples` and subsystem namespaces under it. Related
specifications: [The Kernel Axioms](01-axioms.md),
[Consistency and Independence](02-consistency-and-independence.md),
[Soundness and Limits](03-soundness-and-limits.md),
[Evidence and Trade-offs](04-evidence-and-tradeoffs.md), [Coverage](05-coverage.md),
[JSON, CLI, and Policy Profiles](06-json-cli-policy.md), and the
[Extending the Library](08-extending.md).
## 1. Module map

| Module | Contents |
|---|---|
| `Architecture.Kernel.Syntax` | Carrier types, `Architecture`, derived JSON codecs |
| `Architecture.Kernel.Axioms` | `KernelAxiom`, axiom predicates, `Holds`, `WellFormed`, kernel reflection |
| `Architecture.Kernel.Witness` | `baseArchitecture` reference model |
| `Architecture.Kernel.Consistency` | Consistency theorems |
| `Architecture.Kernel.Independence` | Independence predicate, witnesses, independence theorems |
| `Architecture.Semantics.Evidence` | Provenance filtering, scenario verdicts, goal status, alignment |
| `Architecture.Semantics.Diagnostics` | `Issue`, `diagnosticIssues`, `archOk`, diagnostics reflection |
| `Architecture.Semantics.Tradeoffs` | Options, trade studies, alignment, dominance, achievability |
| `Architecture.Semantics.TradeReport` | `TradeReport`, `analyzeTradeStudy`, membership theorems |
| `Architecture.Semantics.Validation` | Validation problems, checked wrappers, trade-study validation |
| `Architecture.Semantics.Modules` | Layer ordering, module dependency cycles, module policy |
| `Architecture.Semantics.Contracts` | Port contract lookup and compatibility |
| `Architecture.Semantics.Deployment` | Environments, failure domains, replicas, separation |
| `Architecture.Semantics.Security` | Classifications, clearances, trust zones, gateways |
| `Architecture.Semantics.Quantitative` | Scenario thresholds and measured observations |
| `Architecture.Semantics.Governance` | Principals, decisions, waivers, lifecycle, migrations |
| `Architecture.Semantics.Runtime` | `RuntimeIssue`, `runtimeIssues` reconciliation |
| `Architecture.Semantics.Weighted` | Weighted interval utility and robust dominance |
| `Architecture.Semantics.Policy` | Profiles, violations, coverage, gate reports |
| `Architecture.IO.Json` | Default merging, parsers, reconciliation report, encoders |
| `Architecture.Examples.*` | Machine-checked example facts and subsystem examples |
| `Architecture` | Root module importing the library |
| `Main` | `architecture-demo` executable |
| `CheckMain` | `architecture-check` CLI executable |
## 2. Kernel

### `Architecture/Kernel/Syntax.lean`
`abbrev Id := String`. Carrier types (all derive `DecidableEq`, `Repr`,
`Inhabited`, `ToJson`, `FromJson` unless noted):

| Type | Definition |
|---|---|
| `OwnerOf`, `Placement`, `DataStore` | `subject : Id`, `owner : Id`; `component : Id`, `unit : Id`; `id : Id` |
| `WriteAccess`, `ReadAccess` | `writer`/`reader : Id`, `store : Id` |
| `PortDir`, `Port`, `CommMode`, `Connector` | `provided`/`required`; `id`, `owner`, `direction`; `sync`/`async`; `id`, `client`, `server`, `mode` |
| `Priority`, `Goal`, `Scenario` | `critical`/`important`/`optional`; `id`, `priority`; `id`, `goal` |
| `FitnessKind`, `FitnessFunction`, `Verdict`, `EvidenceSourceKind`, `EvidenceSource` | `test`/`monitor`/`review`/`proof`/`analysis`; `id`, `scenario`, `kind`; `pass`/`fail`/`unknown`; source kinds include `manual`; `id`, `kind` |
| `Assessment` | `scenario`, `verdict`, `source`, `artifactVersion`, `recordedAt`, `expiresAt := none`, `observed := none` |
| `Decision`, `PrincipalKind`, `Principal`, `DecisionStatus`, `DecisionRecord`, `DecisionTargetKind`, `DecisionLink` | `id`; `team`/`role`/`person`/`external`; `id`, `kind`; `proposed`/`accepted`/`superseded`/`rejected`; `decision`, `status`, `rationale`; `component`/`goal`/`store`/`module_`/`scenario`; `decision`, `target`, `targetKind` |
| `Module`, `ModuleDependency`, `Layer`, `ModuleLayer`, `PortContract` | `id`; `source`, `target`; `id`, `rank`; `module_`, `layer`; `port`, `name`, `major`, `minor` |
| `EnvironmentKind`, `Environment`, `EnvironmentUnit`, `FailureDomainKind`, `FailureDomain`, `UnitDomain` | `development`/`staging`/`production`; `id`, `kind`; `unit`, `environment`; `region`/`zone`/`node`/`cluster`; `id`, `kind`; `unit`, `domain` |
| `ComponentReplicaPolicy`, `SeparationKind`, `SeparationRequirement` | `component`, `minReplicas`; `differentUnits`/`differentDomains`; `first`, `second`, `kind` |
| `DataClassification`, `DataClassification.rank`, `TrustZone`, `ComponentZone`, `StoreClassification`, `ComponentClearance`, `ZoneGateway` | `publicData`/`internalData`/`confidentialData`/`restrictedData`; rank `0..3`; `id`, `trustLevel`; `component`, `zone`; `store`, `classification`; `component`, `clearance`; `connector`, `approved` |
| `Comparison`, `ScenarioThreshold` | `atLeast`/`atMost`/`equal`; `scenario`, `unit`, `op`, `target` |
| `LifecycleState`, `LifecycleRecord`, `MigrationStatus`, `Migration`, `Waiver`, `RuntimeObservation` | `experimental`/`active`/`deprecated`/`retired`; `component`, `state`, `since`, `replacedBy := none`; `planned`/`inProgress`/`complete`/`rolledBack`; `id`, `fromComponent`, `toComponent`, `status`; `id`, `subject`, `owner`, `reason`, `expiresAt`; `component`, `unit`, `artifactVersion` |
`Architecture` contains all carrier lists with defaults:
`components`, `componentOwners`, `ports`, `connectors`, `stores`,
`storeOwners`, `writes`, `reads`, `deploymentUnits`, `placements`, `goals`,
`goalOwners`, `scenarios`, `fitnessFunctions`, `assessments`, `decisions`,
`decisionOwners`, `principals`, `modules`, `moduleDependencies`, `layers`,
`moduleLayers`, `portContracts`, `environments`, `environmentUnits`,
`failureDomains`, `unitDomains`, `replicaPolicies`,
`separationRequirements`, `trustZones`, `componentZones`,
`dataClassifications`, `componentClearances`, `zoneGateways`,
`scenarioThresholds`, `evidenceSources`, `modelVersion := 0`, `asOf := 0`,
`decisionRecords`, `decisionLinks`, `lifecycle`, `migrations`, and `waivers`.
All list fields default to `[]` and scalar fields to `0` or `none` as declared.
### `Architecture/Kernel/Axioms.lean`
```lean
inductive KernelAxiom
  | uniqueIds | componentOwner | interfaceValidity | dataSovereignty
  | deploymentTotal | goalOwner | goalMeasurable | verificationGrounded
  | decisionOwner | substantive
def kernelAxioms : List KernelAxiom
def KernelAxiom.label : KernelAxiom → String
def noDuplicates (xs : List Id) : Bool
def ownerCount (entries : List OwnerOf) (subject : Id) : Nat
def exactlyOneOwner (entries : List OwnerOf) (subject : Id) : Bool
def findOwner (entries : List OwnerOf) (subject : Id) : Option Id
def checkAxiom : KernelAxiom → Architecture → Bool
def Holds (ax : KernelAxiom) (A : Architecture) : Prop := checkAxiom ax A = true
def WellFormed (A : Architecture) : Prop := ∀ ax ∈ kernelAxioms, Holds ax A
def kernelOk (A : Architecture) : Bool
def kernelViolations (A : Architecture) : List KernelAxiom
```
Predicates `uniqueIds`, `componentOwner`, `interfaceValidity`,
`dataSovereignty`, `deploymentTotal`, `goalOwner`, `goalMeasurable`,
`verificationGrounded`, `decisionOwner`, and `substantive` implement the ten
axioms. Theorems: `kernelOk_eq_true_iff` (`kernelOk A = true ↔ WellFormed A`),
`mem_kernelViolations` (`ax ∈ kernelViolations A ↔ ax ∈ kernelAxioms ∧ ¬ Holds ax A`),
`kernelViolations_eq_nil_iff` (`kernelViolations A = [] ↔ WellFormed A`),
`wellFormed_iff_kernelViolations_eq_nil`, `wellFormed_holds` (axiom membership
implies `Holds`), and `holds_iff_check` (`Holds ax A ↔ checkAxiom ax A = true`).
### Witness, consistency, and independence
`Architecture/Kernel/Witness.lean` defines `baseArchitecture : Architecture`.
`Architecture/Kernel/Consistency.lean` proves `baseArchitecture_wellFormed`,
`baseArchitecture_no_violations`, `kernel_consistent`
(`∃ A, WellFormed A`), and `kernel_consistent_no_violations`
(`∃ A, WellFormed A ∧ kernelViolations A = []`).

`Architecture/Kernel/Independence.lean` defines `checkAllExcept`,
`isIndependenceWitness`, and `Independent (ax : KernelAxiom) : Prop`.
Witnesses: `brokenUniqueIds`, `brokenComponentOwner`,
`brokenInterfaceValidity`, `brokenDataSovereignty`, `brokenDeploymentTotal`,
`brokenGoalOwner`, `brokenGoalMeasurable`, `brokenVerificationGrounded`,
`brokenDecisionOwner`, and `emptyArchitecture`. Theorems:
`isIndependenceWitness_iff`, `independent_of_witness`,
`independent_uniqueIds`, `independent_componentOwner`,
`independent_interfaceValidity`, `independent_dataSovereignty`,
`independent_deploymentTotal`, `independent_goalOwner`,
`independent_goalMeasurable`, `independent_verificationGrounded`,
`independent_decisionOwner`, `independent_substantive`, `kernel_independent`
(`∀ ax ∈ kernelAxioms, Independent ax`), `isIndependenceWitness_iff` (all other
axioms hold and `ax` fails), and `removing_any_axiom_enlarges_models` (a model
of all other axioms violating `ax` exists).
## 3. Semantics

### `Architecture/Semantics/Evidence.lean`
Definitions: `evidenceSourceDeclared`, `assessmentFresh`,
`assessmentProvenanceValid`, `invalidAssessments`, `scenarioAssessments`,
`hasPass`, `hasFail`, `evidenceConflict`, `scenarioSatisfied`,
`scenarioUnverified`, `scenariosForGoal`, `goalHasFailure`, `goalHasAllPass`,
`goalStatus`, `goalSatisfied`, `goalViolated`, `goalUnverified`,
`goalMisaligned`, `allGoalsSatisfied`, `misalignedGoals`, `violatedGoals`, and
`unverifiedGoals`.

`inductive GoalStatus | satisfied | unverified | violated`.

Propositions: `ScenarioSatisfied`, `EvidenceConflict`, `GoalViolated`,
`GoalSatisfied`, `GoalUnverified`, `GoalMisaligned`, `Aligned`, and
`PrebuildReady`. Theorems: `mem_invalidAssessments_iff` (`a` is listed iff
invalid provenance), `scenarioSatisfied_iff` (`hasPass ∧ ¬hasFail`),
`scenarioUnverified_iff` (neither pass nor fail), `evidenceConflict_iff`
(`hasPass ∧ hasFail`), `goalStatus_satisfied_iff` (no failure and all pass),
`goalStatus_violated_iff` (`goalHasFailure`), `goalStatus_unverified_iff` (no
failure and not all pass), `goalMisaligned_iff`, `goalMisaligned_eq_true_iff`,
`allGoalsSatisfied_iff` (`allGoalsSatisfied A = true ↔ Aligned A`), and goal
membership theorems `mem_misalignedGoals`, `mem_violatedGoals`,
`mem_unverifiedGoals`.
### `Architecture/Semantics/Diagnostics.lean`
```lean
inductive Issue
  | axiomViolation (ax : KernelAxiom)
  | evidenceConflict (scenario : Id)
  | goalViolated (goal : Id)
  | goalUnverified (goal : Id)
  | crossOwnerRead (reader : Id) (store : Id) (owner : Id)
def crossOwnerReads (A : Architecture) : List Issue
def evidenceConflicts (A : Architecture) : List Id
def diagnosticIssues (A : Architecture) : List Issue
def archOk (A : Architecture) : Bool := kernelOk A && allGoalsSatisfied A
def ScenarioDeclared (A : Architecture) (sid : Id) : Prop
def CrossOwnerRead (A : Architecture) (reader store owner : Id) : Prop
def IssueHolds (A : Architecture) : Issue → Prop
```
Theorems: `mem_crossOwnerReads_iff`, `mem_crossOwnerReads_exists`,
`mem_evidenceConflicts_iff`, and exact membership theorems
`mem_axiomViolation_issue_iff`, `mem_evidenceConflict_issue_iff`,
`mem_goalViolated_issue_iff`, `mem_goalUnverified_issue_iff`,
`mem_crossOwnerRead_iff`; soundness `diagnosticIssues_sound`
(`i ∈ diagnosticIssues A → IssueHolds A i`); completeness
`kernelViolation_reported`, `evidenceConflict_reported`,
`misalignedGoal_reported`; `archOk_eq_true_iff` (`archOk A = true ↔ WellFormed A
∧ Aligned A`); `clean_implies_wellFormed_and_aligned`;
`wellFormed_and_aligned_implies_archOk`; and `prebuildReady_of_compact`.
### `Architecture/Semantics/Tradeoffs.lean`
```lean
structure DesignOption where id : Id; satisfies : List Id
structure GoalWeight where goal : Id; weight : Nat
structure PartialScore where goal : Id; low : Nat; high : Nat
structure WeightedOption where optionId : Id; scores : List PartialScore
structure OptionVariant where optionId : Id; architecture : Architecture
structure TradeStudy where
  architecture : Architecture
  options : List DesignOption := []
  chosen : Option Id := none
  goalWeights : List GoalWeight := []
  weightedOptions : List WeightedOption := []
  variants : List OptionVariant := []
```
Definitions: `optionById`, `chosenOption`, `optionSatisfies`, `criticalGoals`,
`requiredGoals`, `goalsSatisfied`, `optionFullyAligned`,
`optionRequiredAligned`, `optionCriticalAligned`, `chosenFullyAligned`,
`chosenRequiredAligned`, `chosenCriticalAligned`, `sacrificedGoals`,
`achievable`, `compatible`, `infeasibleGoal`, `forcedTradeoff`, `dominates`,
and `chosenDominatedBy`.

Propositions: `SatisfiesGoal`, `OptionSatisfiesAll`, `OptionFullyAligned`,
`OptionRequiredAligned`, `OptionCriticalAligned`, `ChosenFullyAligned`,
`ChosenRequiredAligned`, `ChosenCriticalAligned`, `Achievable`, `Compatible`,
`Infeasible`, `ForcedTradeoff`, `Dominates`, `ChosenDominatedBy`,
`SacrificedBy`, and `SacrificedByChosen`. Theorems:
`goalsSatisfied_eq_true_iff`, `optionFullyAligned_eq_true_iff`,
`optionRequiredAligned_eq_true_iff`, `optionCriticalAligned_eq_true_iff`
(boolean flags iff all goals in the class are satisfied);
`achievable_eq_true_iff` (some option satisfies `gid`),
`infeasibleGoal_eq_true_iff` (`¬ Achievable`),
`compatible_eq_true_iff` (some option satisfies both),
`forcedTradeoff_eq_true_iff` (`Achievable g ∧ Achievable h ∧ ¬ Compatible g h`),
`dominates_eq_true_iff` (pointwise containment plus strict improvement);
`chosenFullyAligned_iff`, `chosenRequiredAligned_iff`,
`chosenCriticalAligned_iff` (given the resolved option), their `_iff_exists`
forms (`Chosen*Aligned`); `mem_options_of_chosenOption`,
`mem_chosenDominatedBy_iff` (`ChosenDominatedBy`), and
`mem_sacrificedGoals_iff` (`SacrificedBy`).
### `Architecture/Semantics/TradeReport.lean`
Definitions: `goalPairs`, `forcedTradeoffPairs`, `criticalConflictPairs`,
`infeasibleGoalIds`, `sacrificedByChosen`. `TradeReport` fields: `chosen :
Option Id`, `hasChosenOption : Bool`, `chosenFullyAligned : Bool`,
`chosenRequiredAligned : Bool`, `chosenCriticalAligned : Bool`,
`chosenDominatedBy : List Id`, `sacrificedGoals : List Id`,
`infeasibleGoals : List Id`, `forcedTradeoffs : List (Id × Id)`, and
`criticalConflicts : List (Id × Id)`. `analyzeTradeStudy : TradeStudy →
TradeReport`. Theorems: `mem_sacrificedByChosen_iff` (`gid` sacrificed by the
resolved chosen option), `mem_forcedTradeoffPairs_iff` (declared pair is a
`ForcedTradeoff`), and `mem_criticalConflictPairs_iff` (declared critical-goal
pair is a `ForcedTradeoff`).
### `Architecture/Semantics/Validation.lean`
```lean
inductive EntitySort
  | principal | module_ | layer | moduleLayer | portContract | environment
  | environmentUnit | failureDomain | unitDomain | replicaPolicy
  | separationRequirement | trustZone | componentZone | storeClassification
  | componentClearance | zoneGateway | scenarioThreshold | evidenceSource
  | assessment | decisionRecord | decisionLink | lifecycle | migration
  | waiver | option | goalWeight | weightedOption | variant
inductive ConstraintCode
  | selfSeparation | selfMigration | unknownDecisionTarget
  | duplicateGoalSatisfaction | duplicateScore | invalidScoreInterval
  | variantSatisfactionMismatch | invalidProvenance
inductive ValidationProblem
  | kernelAxiom (ax : KernelAxiom)
  | duplicateEntity (sort : EntitySort) (id : Id)
  | danglingReference (sort : EntitySort) (id : Id)
  | invalidConstraint (code : ConstraintCode) (subject : Id)
inductive TradeStudyProblem
  | architecture (problem : ValidationProblem)
  | duplicateOption (id : Id)
  | unknownSatisfiedGoal (optionId : Id) (goal : Id)
  | duplicateSatisfiedGoal (optionId : Id) (goal : Id)
  | chosenNotFound (id : Id)
  | duplicateGoalWeight (goal : Id)
  | unknownWeightedGoal (goal : Id)
  | duplicateWeightedOption (optionId : Id)
  | unknownWeightedOption (optionId : Id)
  | unknownScoreGoal (optionId : Id) (goal : Id)
  | invalidScoreInterval (optionId : Id) (goal : Id)
  | duplicateVariant (optionId : Id)
  | unknownVariant (optionId : Id)
  | missingVariant (optionId : Id)
  | variantArchitecture (optionId : Id) (problem : ValidationProblem)
  | variantSatisfactionMismatch (optionId : Id) (goal : Id)
  | invalidConstraint (code : ConstraintCode) (subject : Id)
  | optionCoverageShortfall (required actual : Nat)
```
Definitions: `duplicateIds`, `unknownIds`, `duplicateProblems`,
`danglingProblems`, `decisionLinkTargetExists`, `connectorPortOwner`,
`connectorIsSelf`, `selfConnectors`, `architectureValidationProblems`,
`architectureValid`, `derivedSatisfiedGoals`, `variantMismatches`,
`variantProblems`, `tradeStudyProblems`, `tradeStudyWellFormed`, and
`TradeStudyWellFormed`. Structures: `CheckedArchitecture` (`value :
Architecture`, `valid : architectureValidationProblems value = []`) and
`CheckedTradeStudy` (`value : TradeStudy`, `valid : tradeStudyProblems value =
[]`). Checkers: `checkArchitecture : Architecture → Except (List
ValidationProblem) CheckedArchitecture` and `checkTradeStudy : TradeStudy →
Except (List TradeStudyProblem) CheckedTradeStudy`.

Theorems: `architectureValid_eq_true_iff` (`valid = true ↔` empty problem list),
`checkArchitecture_ok_iff` (`∃ c, checkArchitecture A = .ok c ↔ valid A`),
`checkArchitecture_ok_sound` (`.ok c` gives `c.value = A` and empty problems),
`checkedArchitecture_kernelOk` (every checked architecture has `kernelOk`),
`tradeStudyWellFormed_eq_true_iff` (`= true ↔` empty trade-study problems),
`checkTradeStudy_ok_iff`, and `checkTradeStudy_ok_sound` (`c.value = S` and
empty problem list).
### `Architecture/Semantics/Modules.lean`
Definitions: `moduleLayerOf`, `layerRankOf`, `dependencyLayerViolation`,
`layerViolations`, `expandModules`, `reachableWithin`,
`hasDependencyCycleFrom`, `cyclicModules`, and `modulePolicyOk`. Example
namespace `Architecture.Examples.Modules`: `layeredModulesArchitecture`,
`reverseLayerArchitecture`, `cyclicModulesArchitecture`, and theorems
`layered_no_layer_violations`, `layered_no_cycles`, `layered_modulePolicyOk`,
`reverse_layer_violation_mem`, `reverse_layer_violation_target`,
`cyclic_layerViolations_nil`, `cyclic_web_mem`, `cyclic_orders_mem`,
`cyclic_modules_eq`, `cyclic_modules_nonempty`, and
`cyclic_modulePolicyOk_false`.
### `Architecture/Semantics/Contracts.lean`
Definitions: `portContractFor`, `contractsCompatible`,
`missingContractConnectors`, `incompatibleContractConnectors`, and
`contractsOk`. `contractsCompatible` requires equal `name` and `major` and
`client.minor <= server.minor`. Example namespace
`Architecture.Examples.Contracts`: `compatibleContractsArchitecture`,
`minorMismatchContractsArchitecture`, `majorMismatchContractsArchitecture`,
`missingServerContractArchitecture`, and theorems
`compatible_missing_nil`, `compatible_incompatible_nil`,
`compatible_contractsOk`, `minorMismatch_incompatible_mem`,
`minorMismatch_contractsOk_false`, `majorMismatch_incompatible_mem`,
`majorMismatch_contractsOk_false`, `missingServer_missing_mem`,
`missingServer_missing_eq`, and `missingServer_contractsOk_false`.
### `Architecture/Semantics/Deployment.lean`
Definitions: `environmentOfUnit`, `failureDomainOfUnit`, `placementsOf`,
`distinctDomainsOfComponent`, `replicaDeficits`, `failureDomainDeclared`,
`unitsShareFailureDomain`, `placementsViolateSeparation`,
`separationViolated`, `separationViolations`, `unitsMissingEnvironment`,
`unitsMissingFailureDomain`, and `deploymentPolicyOk`. Example namespace
`Architecture.Examples.Deployment`: `resilientDeploymentArchitecture`,
`singleDomainOrdersArchitecture`, `coLocatedInOneUnitArchitecture`,
`sameFailureDomainArchitecture`, `unitMissingEnvironmentArchitecture`,
`unitMissingFailureDomainArchitecture`, with theorems including
`resilient_distinctDomains_orders`, `resilient_replicaDeficits_nil`,
`resilient_separationViolations_nil`, `resilient_deploymentPolicyOk`,
`resilient_unitsMissingEnvironment_nil`,
`resilient_unitsMissingFailureDomain_nil`,
`singleDomain_orders_deficit_mem`, `singleDomain_replicaDeficits_eq`,
`coLocatedUnit_separationViolations_nonempty`,
`coLocatedUnit_separationViolation_mem`, `coLocatedUnit_deploymentPolicyOk_false`,
`sameDomain_separationViolations_nonempty`,
`sameDomain_separationViolation_mem`, `sameDomain_deploymentPolicyOk_false`,
`unitMissingEnvironment_prod_c_mem`, `unitMissingEnvironment_eq`,
`unitMissingEnvironment_failureDomains_nil`,
`unitMissingFailureDomain_prod_c_mem`, `unitMissingFailureDomain_eq`, and
`unitMissingFailureDomain_environments_nil`.
### `Architecture/Semantics/Security.lean`
Definitions: `clearanceFor`, `classificationForStore`, `zoneOfComponent`,
`DataAccessViolation` (`component`, `store`, `held`, `required`),
`dataAccessViolationFor`, `dataAccessViolations`, `portOwnerComponent`,
`connectorClientComponent`, `connectorServerComponent`, `connectorOwner`,
`connectorIsCrossZone`, `gatewayApproved`, `unauthorizedCrossZoneConnectors`,
and `securityPolicyOk`. Example namespace `Architecture.Examples.Security`:
`webToOrdersConnector`, `compliantSecurityArchitecture`,
`ungatedSecurityArchitecture`, `unapprovedGatewayArchitecture`,
`webReadsOrdersArchitecture`, `publicClearanceOrdersArchitecture`, and
theorems `compliant_connectorOwner`, `compliant_connectorIsCrossZone`,
`compliant_dataAccessViolations_nil`,
`compliant_unauthorizedCrossZoneConnectors_nil`,
`compliant_securityPolicyOk`, `ungated_unauthorized_eq`,
`ungated_securityPolicyOk_false`, `unapprovedGateway_unauthorized_eq`,
`unapprovedGateway_securityPolicyOk_false`,
`webReadsOrders_dataAccessViolations_eq`,
`webReadsOrders_violation_mem`, `webReadsOrders_dataAccessViolations_nonempty`,
`webReadsOrders_securityPolicyOk_false`,
`publicClearanceOrders_dataAccessViolations_eq`,
`publicClearanceOrders_ownerWriteViolation_mem`, and
`publicClearanceOrders_securityPolicyOk_false`.
### `Architecture/Semantics/Quantitative.lean`
Definitions: `thresholdFor`, `thresholdMet`, `ThresholdIssue`
(`missingObservation`, `missingMeasuredValue`, `thresholdViolation`),
`quantitativeIssues`, and `quantitativeOk`. Example namespace
`Architecture.Examples.Quantitative`: `withThreshold`, `noObservedValue`,
`noAssessments`, `failingAssessment`, and theorems `atMost_met_clean`,
`atMost_met_ok`, `atMost_violated`, `missing_measured_value`,
`missing_observation`, `no_threshold_clean`, `no_threshold_ok`,
`failing_is_unobserved`, `comparisons`, `thresholdFor_found`, and
`thresholdFor_missing`.
### `Architecture/Semantics/Governance.lean`
Definitions: `principalDeclared`, `ownerPrincipalViolations`,
`missingDecisionRecords`, `missingDecisionLinks`, `expiredWaivers`,
`retiredComponentsInUse`, `deprecatedWithoutReplacement`,
`incompleteMigrations`, and `governancePolicyOk`. Example namespace
`Architecture.Examples.Governance`: `governedArchitecture` and variants
(`missingPrincipalArchitecture`, `missingRecordArchitecture`,
`missingLinkArchitecture`, `expiredWaiverArchitecture`,
`currentWaiverArchitecture`, `retiredOrdersArchitecture`,
`deprecatedArchitecture`, `migratingArchitecture`) with theorems
`base_owner_principal_violations_nil`, `base_missing_decision_records`,
`base_missing_decision_links`, `base_policy_not_ok`,
`governed_owner_violations_nil`, `governed_missing_records_nil`,
`governed_missing_links_nil`, `governed_expired_waivers_nil`,
`governed_retired_in_use_nil`, `governed_deprecated_without_replacement_nil`,
`governed_policy_ok`, `missing_principal_reported`, `missing_record_reported`,
`missing_link_reported`, `expired_waiver_reported`,
`current_waiver_not_expired`, `retired_orders_in_use`,
`retired_orders_break_policy`, `deprecated_without_replacement_reported`,
`deprecated_without_replacement_breaks_policy`, and
`incomplete_migrations_reported`.
### `Architecture/Semantics/Runtime.lean`
```lean
inductive RuntimeIssue
  | unknownComponent (component : Id)
  | unknownUnit (unit : Id)
  | unplacedObservation (component : Id) (unit : Id)
  | versionMismatch (component : Id) (expected : Nat) (actual : Nat)
  | digestMismatch (component : Id) (expected actual : String)
  | environmentMismatch (component : Id) (unit : Id) (expected actual : Id)
  | missingPlacement (component : Id) (unit : Id)
  | missingComponent (component : Id)
  | duplicateObservation (component : Id) (unit : Id)
  | conflictingObservation (component : Id) (unit : Id)
  | missingObservationSource (component : Id) (unit : Id)
  | missingObservationTimestamp (component : Id) (unit : Id)
  | futureObservation (component : Id) (unit : Id) (collectedAt : Nat)
  | staleObservation (component : Id) (unit : Id) (age maxAge : Nat)
def expectedArtifactVersion (A : Architecture) (component : Id) : Nat
def expectedArtifactDigest (A : Architecture) (component : Id) : Option String
def runtimeIssuesFor (A : Architecture) (now maxAge : Nat)
    (requireProvenance : Bool) (observations : List RuntimeObservation) :
    List RuntimeIssue
def runtimeIssues (A : Architecture) (observations : List RuntimeObservation) :
    List RuntimeIssue
structure RuntimeReconciliationReport where
  profile : PolicyProfile
  architectureValid : Bool
  gateAccepted : Bool
  policyViolations : List PolicyViolation
  issues : List RuntimeIssue
  clean : Bool
def runtimeReconciliationReportWith (P : PolicyProfile) (now maxAge : Nat)
    (requireProvenance : Bool) (A : Architecture)
    (observations : List RuntimeObservation) : RuntimeReconciliationReport
def runtimeReconciliationReport (P : PolicyProfile) (A : Architecture)
    (observations : List RuntimeObservation) : RuntimeReconciliationReport
```
`clean` requires both policy-gate acceptance and no runtime issues. Example
namespace `Architecture.Examples.Runtime`: `stagedArchitecture` and theorems
`runtime_clean`, `runtime_unknown_component`, `runtime_unknown_unit`,
`runtime_unplaced_observation`, `runtime_version_mismatch`,
`runtime_missing_component`, `runtime_issue_ordering`, and
`runtime_stale_observation_reported`.
### `Architecture/Semantics/Weighted.lean`
Definitions: `goalWeightFor`, `weightedOptionFor`, `partialScoreFor`,
`utilityLower`, `utilityUpper`, `robustlyDominates` (`better != worse &&
utilityLower S better >= utilityUpper S worse &&
utilityUpper S better > utilityUpper S worse`), `weightedChosenDominatedBy`,
and `weightedFrontier`. Example namespace `Architecture.Examples.Weighted`:
`weightedStudy`, `identicalStudy`, `upperTieStudy`, `missingWeightStudy`,
`missingScoreStudy`, `unresolvedChosenStudy`, and theorems
`goalWeight_present`, `goalWeight_missing`, `partialScore_b`,
`partialScore_missing_goal`, `partialScore_missing_option`, `utility_a`,
`utility_b`, `utility_c`, `b_robustly_dominates_a`,
`c_robustly_dominates_a`, `b_does_not_robustly_dominate_c`,
`c_does_not_robustly_dominate_b`, `chosen_a_dominated_by_b_and_c`,
`weighted_frontier_b_and_c`, `identical_intervals_not_dominating`,
`identical_intervals_frontier`, `upper_tie_not_dominating`,
`upper_tie_frontier`, `missing_weight_contributes_zero`,
`missing_score_contributes_zero`, `unresolved_chosen_empty`, and
`no_chosen_empty`.
### `Architecture/Semantics/Policy.lean`
```lean
inductive CoverageMetric
  | components | goals | scenarios | decisions
  | componentZones | componentClearances | storeClassifications
  | scenarioThresholds | modules | lifecycle | replicaPolicies
structure CoverageShortfall where metric : CoverageMetric; required actual : Nat
```
`PolicyProfile` fields with defaults: `requireOwnerPrincipals := true`,
`requireDecisionRecords := false`, `requireDecisionLinks := false`,
`requireNoCrossOwnerReads := false`, `requireModulePolicy := false`,
`forbidSelfConnectors := false`, `requireConnectorContracts := false`,
`requireDeploymentDomains := false`, `requireSecurityPolicy := false`,
`requireQuantitativeTargets := false`, `rejectExpiredWaivers := true`,
`rejectRetiredInUse := true`, `rejectDeprecatedWithoutReplacement := false`,
`rejectIncompleteMigrations := false`, `requireOptionVariants := false`,
`requireModuleCoverage := false`, `requireLifecycleCoverage := false`,
`requireEvidenceExpiry := false`, `requireEvidenceBinding := false`,
`minComponents := 0`, `minGoals := 0`, `minScenarios := 0`,
`minDecisions := 0`, `minTradeOptions := 0`. Presets:
`PolicyProfile.minimal`, `PolicyProfile.standard`, `PolicyProfile.strict`
(see [JSON, CLI, and Policy Profiles](06-json-cli-policy.md)).
```lean
inductive PolicyViolation
  | ownerNotPrincipal (entry : OwnerOf)
  | missingDecisionRecord (decision : Id)
  | missingDecisionLink (decision : Id)
  | expiredWaiver (waiver : Id)
  | retiredComponentInUse (component : Id)
  | deprecatedWithoutReplacement (component : Id)
  | incompleteMigration (migration : Id)
  | crossOwnerReadIssue (reader store owner : Id)
  | layerViolation (dependency : ModuleDependency)
  | dependencyCycle (module_ : Id)
  | missingPortContract (connector : Id)
  | incompatiblePortContract (connector : Id)
  | replicaDeficit (component : Id)
  | separationViolation (requirement : SeparationRequirement)
  | unitMissingEnvironment (unit : Id)
  | unitMissingFailureDomain (unit : Id)
  | productionEnvironmentWithoutFailureDomain (environment : Id)
  | dataAccessViolation (violation : DataAccessViolation)
  | unauthorizedCrossZone (connector : Id)
  | thresholdIssue (issue : ThresholdIssue)
  | selfConnector (connector : Id)
  | coverageShortfall (shortfall : CoverageShortfall)
  | evidenceWithoutExpiry (assessment : Assessment)
  | unboundEvidence (assessment : Assessment)
```
Definitions: `coverageCheck`, `architectureCoverageViolations`,
`policyViolationRule`, `policyViolationSubjects`, `waiverApplies`,
`rawPolicyViolations`, `policyViolations` (active waivers filtered),
`waivedPolicyViolations`, `problemListOk`, `variantCoverageProblems`,
`optionCoverageProblems`, `tradeStudyPolicyProblems`, `gateReport`, and
`tradeStudyGateReport`. `ArchitectureGateReport` fields: `profile`,
`architectureValid`, `kernelOk`, `aligned`, `archOk`, `validationProblems`,
`diagnosticIssues`, `invalidAssessments`, `policyViolations`,
`waivedPolicyViolations`, `accepted`. `TradeStudyGateReport` fields: `profile`,
`problems`, `wellFormed`, `report`, `weightedFrontier`,
`weightedChosenDominatedBy`, `accepted`. Theorems:
`problemListOk_eq_true_iff` (`problemListOk xs = true ↔ xs = []`),
`gateReport_accepted_iff` (accepted iff valid, `archOk`, and no policy
violations), `variantCoverageProblems_nil_iff` (empty under variant coverage
precisely when enabled profiles need no missing variants), and
`tradeStudyGateReport_accepted_iff` (accepted iff base and policy problems are
empty).
## 4. `Architecture/IO/Json.lean` and `Architecture/IO/Sha256.lean`

Namespace `Architecture.IO`. `Json.lean` definitions: `mergeJsonFuel`,
`defaultAssessmentJson`, `defaultLifecycleJson`, `defaultWaiverJson`,
`defaultGatewayJson`, `defaultObservationJson`, `applyArrayTemplate`,
`normalizeArchitectureFields`, `mergeArchitectureDefaults`,
`normalizeVariantElement`, `defaultTradeStudyJson`, `mergeTradeStudyDefaults`,
strict validators (`validateArchitectureKeys`, `validateTradeStudyKeys`,
`validatePolicyProfileKeys`, `validateObservationsKeys`,
`validateWeightedOptionArray`, `validateVariantArray`), parsers
(`parseArchitectureJsonWith`, `parseArchitectureJson`,
`parseTradeStudyJsonWith`, `parseTradeStudyJson`, `parsePolicyJsonWith`,
`parsePolicyJson`, `parseRuntimeObservationsJsonWith`,
`parseRuntimeObservationsJson`), `BaselineFile`, `parseBaselineJsonWith`,
`parseBaselineJson`, `encodeJson`, `encodeArchitecture`, `encodeTradeStudy`,
`encodePolicyProfile`, `encodeArchitectureReport`, `encodeTradeStudyReport`,
and `encodeBaselineFile`.
`Sha256.lean` defines `sha256K`, `rotr32`, `sha256Pad`, `sha256Schedule`,
`sha256Compress`, `sha256HexOfBytes`, and `sha256Hex`.

Defaulting, strict unknown-key rejection, report metadata, baseline and policy
behavior are specified in [JSON, CLI, and Policy Profiles](06-json-cli-policy.md).
## 5. Examples

| Module | Key definitions and theorems |
|---|---|
| `Architecture/Examples/Valid.lean` (`Architecture.Examples`) | `base_diagnosticIssues_nil`, `base_archOk`, `base_aligned`, `base_wellFormed`, `base_prebuildReady`, `base_goal_satisfied` |
| `Architecture/Examples/Issues.lean` (`Architecture.Examples`) | `sharedDatabaseArchitecture`, `contradictoryEvidenceArchitecture`, `misalignedArchitecture`, `prebuildArchitecture`; `sharedDatabase_reports_sovereignty`, `sharedDatabase_reports_crossOwnerRead`, `sharedDatabase_not_ok`, `contradictory_reports_conflict`, `contradictory_reports_violated_goal`, `misaligned_reports_violated_goal`, `misaligned_not_aligned`, `prebuild_diagnosticIssues`, `prebuild_kernelOk`, `prebuild_evidenceConflicts_nil`, `prebuild_violatedGoals_nil`, `prebuild_prebuildReady`, `prebuild_not_aligned`, `empty_reports_substantive`, `emptyArchitecture_not_ok`, `brokenInterface_reported`, `brokenOwnership_reported` |
| `Architecture/Examples/Tradeoffs.lean` (`Architecture.Examples`) | `tradeArchitecture`, `overconstrainedStudy`, `dominatedStudy`, `alignedStudy`, `infeasibleStudy`; `tradeArchitecture_clean`, `tradeArchitecture_ok`, `overconstrained_critical_conflict`, `overconstrained_chosen_not_critical_aligned`, `overconstrained_forced_latency_cost`, `overconstrained_cost_audit_compatible`, `dominated_chosen_dominated`, `dominated_sacrificed`, `dominated_critical_aligned_but_not_fully`, `aligned_all_good`, `infeasible_goals_are_gaps`, `report_chosen_critical_aligned_iff`, `report_chosen_required_aligned_iff`, `report_chosen_fully_aligned_iff` |
| `Architecture/Examples/Validation.lean` (`Architecture.Examples.Validation`) | `danglingContractArchitecture`, `duplicateOptionStudy`, `unknownGoalStudy`, `missingChosenStudy`, `staleAssessmentArchitecture`; `base_architecture_valid`, `checkArchitecture_base_ok`, `danglingContract_reported`, `danglingContract_not_valid`, `valid_overconstrained_trade_study`, `duplicateOption_reported`, `duplicateOption_dominator_not_hidden`, `duplicateOption_not_well_formed`, `unknownGoal_reported`, `missingChosen_reported`, `staleAssessment_validation_problem`, `staleAssessment_ignored`, `staleAssessment_not_ok` |
| `Architecture/Examples/Assurance.lean` (`Architecture.Examples.Assurance`) | `verifiedArchitecture`, `latencyOnlyVariant`, `costAuditVariant`, `variantStudy`, `mismatchedVariantStudy`, `selfConnectorArchitecture`, `verifiedWithoutSecurity`, `mixedMeasurementArchitecture`, policy fixtures (`moduleOnlyPolicy`, `contractsOnlyPolicy`, `deploymentOnlyPolicy`, `securityOnlyPolicy`, `quantitativeOnlyPolicy`, `selfConnectorPolicy`, `twoDecisionCoveragePolicy`); `verifiedArchitecture_valid`, `verifiedArchitecture_strict_accepted`, `verifiedArchitecture_strict_no_violations`, `latencyOnly_derived`, `costAudit_derived`, `variantStudy_well_formed`, `variantStudy_strict_accepted`, `mismatchedVariant_reported`, `mismatchedVariant_not_accepted`, `base_minimal_gate_accepted`, `base_standard_gate_rejected`, `base_standard_missing_record`, `reverseLayer_policy_reports`, `badContract_policy_reports`, `replicaDeficit_policy_reports`, `dataAccess_policy_reports`, `threshold_policy_reports`, `selfConnector_kernel_ok`, `selfConnector_policy_reported`, `coverageShortfall_reported`, `strict_rejects_missing_security_coverage`, `strict_rejects_verifiedWithoutSecurity`, `strict_rejects_missing_threshold_coverage`, `strict_rejects_missing_module_coverage`, `strict_rejects_missing_lifecycle_coverage`, `strict_rejects_missing_replica_policy_coverage`, `mixed_pass_reports_missing_measurement` |
Examples co-located in module files use subsystem namespaces:
`Architecture.Examples.Modules` (`Semantics/Modules.lean`),
`Architecture.Examples.Contracts` (`Semantics/Contracts.lean`),
`Architecture.Examples.Deployment` (`Semantics/Deployment.lean`),
`Architecture.Examples.Security` (`Semantics/Security.lean`),
`Architecture.Examples.Quantitative` (`Semantics/Quantitative.lean`),
`Architecture.Examples.Governance` (`Semantics/Governance.lean`),
`Architecture.Examples.Runtime` (`Semantics/Runtime.lean`), and
`Architecture.Examples.Weighted` (`Semantics/Weighted.lean`).
## 6. Executables, CLI, and commands

`Main.lean` defines `main : IO Unit`, built as `architecture-demo`, printing
kernel, diagnostics, trade-study, validation, and gate results for the example
architectures. `CheckMain.lean` implements `parseOptions`, `CliOptions`, `usage`,
`commandHelp`, `emitError`, `emitUsageError`, `readSource`, `emitOutput`,
`mergeMeta`, `metaFields`, baseline fingerprint/apply helpers, `sarifReport`,
`junitReport`, renderers, and command runners for `validate-architecture`,
`validate-trade`, `reconcile-architecture`, `init`, `show-policy`, and
`explain`, built as `architecture-check`:
```text
architecture-check validate-architecture FILE --as-of UNIX [options]
architecture-check validate-trade FILE --as-of UNIX [options]
architecture-check reconcile-architecture FILE OBSERVATIONS --as-of UNIX [options]
architecture-check show-policy [--minimal|--standard|--strict] [--output FILE]
architecture-check init [--output FILE]
architecture-check explain CODE
architecture-check --help | --version
```
See [JSON, CLI, and Policy Profiles](06-json-cli-policy.md) for options, exit
codes, report fields, and all schemas under [`schema/`](../schema/README.md).
Commands:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build architecture-check
lake exe architecture-demo
lake exe architecture-check validate-architecture examples/verified_architecture.json --strict --as-of 100
lake exe architecture-check validate-trade examples/verified_trade_study.json --strict --as-of 100
lake exe architecture-check reconcile-architecture examples/verified_architecture.json examples/runtime_observations.json --strict --as-of 100
lake env lean scripts/AxiomAudit.lean
./scripts/verify.sh
```
`scripts/AxiomAudit.lean` prints logical axiom dependencies of audited
theorems; `scripts/check_forbidden.py` rejects proof shortcuts;
`scripts/check_doc_links.py` checks documentation links;
`scripts/check_extension.py` verifies extension invariants;
`scripts/check_schemas.py` independently validates input schemas, report/error
envelopes, baselines, CLI exits, waivers, reconciliation, and formats;
`scripts/verify.sh` runs all checks, builds with a sorry-warning gate, runs the
axiom audit, runs the demo, and CLI smoke tests. `Makefile` provides `build`,
`demo`, `cli`, `schema-check`, `audit`, `extension-check`, `verify`, and
`clean` targets. See [Extending the Library](08-extending.md).
## 7. Reflection status and limits

- Proved entry points: `kernelOk_eq_true_iff`, `mem_kernelViolations`,
  `diagnosticIssues_sound`, issue-membership theorems, `archOk_eq_true_iff`,
  evidence/goal-status `iff` theorems, trade `*_eq_true_iff` and report
  membership theorems, validation/checker theorems, `gateReport_accepted_iff`,
  and `tradeStudyGateReport_accepted_iff`.
- Optional-layer predicates in `Modules`, `Contracts`, `Deployment`, `Security`,
  `Quantitative`, `Governance`, `Runtime`, and `Weighted` are decidable and
  `decide`-tested; they lack general `iff`/soundness theorems.
- Module cycle detection is bounded by `A.modules.length + 1`; contracts model
  name/major/minor; deployment checks labels, replicas, production failure
  domains, and separation; security checks classification, zone, gateway
  metadata (declared approver/expiry), and trust downgrades; weighted utility is
  `Nat` interval arithmetic without probabilities; quantitative thresholds are
  integer comparisons with observed units; runtime reconciliation now
  participates in CLI policy-acceptance (`clean = gateAccepted && issues.empty`).
- Evidence truth, source authenticity, cryptographic signature verification,
  model extraction, and runtime observation authenticity remain external trust
  boundaries. Strict unknown-key rejection, report SHA-256 metadata, baseline
  fingerprints, and closed schemas are implemented and tested; JSON parsing
  still has no general Lean roundtrip theorem. The library checks finite
  submitted models and claims no deductive completeness or causal explanation;
  see [Soundness and Limits](03-soundness-and-limits.md).
