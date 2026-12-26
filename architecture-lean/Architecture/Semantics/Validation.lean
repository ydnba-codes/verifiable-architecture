import Std
import Lean.Data.Json
import Architecture.Kernel.Axioms
import Architecture.Semantics.Evidence
import Architecture.Semantics.Tradeoffs

namespace Architecture

open Lean

inductive EntitySort where
  | principal
  | module_
  | layer
  | moduleLayer
  | portContract
  | environment
  | environmentUnit
  | failureDomain
  | unitDomain
  | replicaPolicy
  | separationRequirement
  | trustZone
  | componentZone
  | storeClassification
  | componentClearance
  | zoneGateway
  | scenarioThreshold
  | evidenceSource
  | assessment
  | decisionRecord
  | decisionLink
  | lifecycle
  | migration
  | waiver
  | declassifier
  | connectorProtocol
  | attester
  | option
  | goalWeight
  | weightedOption
  | variant
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive ConstraintCode where
  | selfSeparation
  | selfMigration
  | unknownDecisionTarget
  | duplicateGoalSatisfaction
  | duplicateScore
  | invalidScoreInterval
  | variantSatisfactionMismatch
  | invalidProvenance
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Structured validation problem with a machine-readable sort/code. -/
inductive ValidationProblem where
  | kernelAxiom (ax : KernelAxiom)
  | duplicateEntity (sort : EntitySort) (id : Id)
  | danglingReference (sort : EntitySort) (id : Id)
  | invalidConstraint (code : ConstraintCode) (subject : Id)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Trade-study validation problems, including architecture problems and
variant/satisfaction consistency. -/
inductive TradeStudyProblem where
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
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

def duplicateIds (xs : List Id) : List Id :=
  (xs.eraseDups).filter (fun x => xs.count x > 1)

def unknownIds (declared refs : List Id) : List Id :=
  (refs.filter (fun r => !declared.contains r)).eraseDups

def duplicateProblems (sort : EntitySort) (ids : List Id) : List ValidationProblem :=
  (duplicateIds ids).map (fun id => .duplicateEntity sort id)

def danglingProblems (sort : EntitySort) (declared refs : List Id) : List ValidationProblem :=
  (unknownIds declared refs).map (fun id => .danglingReference sort id)

def decisionLinkTargetExists (A : Architecture) (l : DecisionLink) : Bool :=
  match l.targetKind with
  | .component => A.components.contains l.target
  | .goal => A.goals.any (fun g => g.id == l.target)
  | .store => A.stores.any (fun s => s.id == l.target)
  | .module_ => A.modules.any (fun m => m.id == l.target)
  | .scenario => A.scenarios.any (fun s => s.id == l.target)

/-- Owner component of a port, if the port is declared. -/
def connectorPortOwner (A : Architecture) (portId : Id) : Option Id :=
  (A.ports.find? (fun p => p.id == portId)).map Port.owner

/-- True when both connector endpoints resolve to ports of the same component.
Such self-connectors are permitted by the kernel and can be rejected by policy. -/
def connectorIsSelf (A : Architecture) (k : Connector) : Bool :=
  match connectorPortOwner A k.client, connectorPortOwner A k.server with
  | some clientOwner, some serverOwner => clientOwner == serverOwner
  | _, _ => false

/-- Connector IDs joining two ports owned by the same component. -/
def selfConnectors (A : Architecture) : List Id :=
  (A.connectors.filter (fun k => connectorIsSelf A k)).map Connector.id

def selfSeparationValidationProblems (A : Architecture) : List ValidationProblem :=
  A.separationRequirements.filterMap (fun r =>
    if r.first == r.second then
      some (.invalidConstraint .selfSeparation r.first)
    else none)

def selfMigrationValidationProblems (A : Architecture) : List ValidationProblem :=
  A.migrations.filterMap (fun m =>
    if m.fromComponent == m.toComponent then
      some (.invalidConstraint .selfMigration m.fromComponent)
    else none)

def invalidProvenanceValidationProblems (A : Architecture) : List ValidationProblem :=
  (A.assessments.filter (fun a => !assessmentProvenanceValid A a)).map
    (fun a => .invalidConstraint .invalidProvenance a.scenario)

def unknownDecisionTargetValidationProblems (A : Architecture) : List ValidationProblem :=
  A.decisionLinks.filterMap (fun l =>
    if decisionLinkTargetExists A l then none
    else some (.invalidConstraint .unknownDecisionTarget l.target))

def lifecycleReplacementValidationProblems (A : Architecture) : List ValidationProblem :=
  A.lifecycle.filterMap (fun l =>
    match l.replacedBy with
    | none => none
    | some c => if A.components.contains c then none
                else some (.danglingReference .lifecycle c))

/-- The individual sublist generators for structural validation problems, in
report order. -/
def architectureValidationProblemLists (A : Architecture) : List (List ValidationProblem) :=
  [ (kernelViolations A).map .kernelAxiom
  , duplicateProblems .principal (A.principals.map Principal.id)
  , duplicateProblems .module_ (A.modules.map Module.id)
  , duplicateProblems .layer (A.layers.map Layer.id)
  , duplicateProblems .moduleLayer (A.moduleLayers.map ModuleLayer.module_)
  , danglingProblems .module_ (A.modules.map Module.id)
      (A.moduleDependencies.map ModuleDependency.source ++
        A.moduleDependencies.map ModuleDependency.target)
  , danglingProblems .moduleLayer (A.modules.map Module.id)
      (A.moduleLayers.map ModuleLayer.module_)
  , danglingProblems .layer (A.layers.map Layer.id)
      (A.moduleLayers.map ModuleLayer.layer)
  , duplicateProblems .portContract (A.portContracts.map PortContract.port)
  , danglingProblems .portContract (A.ports.map Port.id)
      (A.portContracts.map PortContract.port)
  , duplicateProblems .environment (A.environments.map Environment.id)
  , duplicateProblems .environmentUnit (A.environmentUnits.map EnvironmentUnit.unit)
  , danglingProblems .environmentUnit A.deploymentUnits
      (A.environmentUnits.map EnvironmentUnit.unit)
  , danglingProblems .environment (A.environments.map Environment.id)
      (A.environmentUnits.map EnvironmentUnit.environment)
  , duplicateProblems .failureDomain (A.failureDomains.map FailureDomain.id)
  , duplicateProblems .unitDomain (A.unitDomains.map UnitDomain.unit)
  , danglingProblems .unitDomain A.deploymentUnits
      (A.unitDomains.map UnitDomain.unit)
  , danglingProblems .failureDomain (A.failureDomains.map FailureDomain.id)
      (A.unitDomains.map UnitDomain.domain)
  , duplicateProblems .replicaPolicy (A.replicaPolicies.map ComponentReplicaPolicy.component)
  , danglingProblems .replicaPolicy A.components
      (A.replicaPolicies.map ComponentReplicaPolicy.component)
  , danglingProblems .separationRequirement A.components
      (A.separationRequirements.map SeparationRequirement.first ++
        A.separationRequirements.map SeparationRequirement.second)
  , selfSeparationValidationProblems A
  , duplicateProblems .trustZone (A.trustZones.map TrustZone.id)
  , duplicateProblems .componentZone (A.componentZones.map ComponentZone.component)
  , danglingProblems .componentZone A.components
      (A.componentZones.map ComponentZone.component)
  , danglingProblems .trustZone (A.trustZones.map TrustZone.id)
      (A.componentZones.map ComponentZone.zone)
  , duplicateProblems .storeClassification (A.dataClassifications.map StoreClassification.store)
  , danglingProblems .storeClassification (A.stores.map DataStore.id)
      (A.dataClassifications.map StoreClassification.store)
  , duplicateProblems .componentClearance (A.componentClearances.map ComponentClearance.component)
  , danglingProblems .componentClearance A.components
      (A.componentClearances.map ComponentClearance.component)
  , duplicateProblems .zoneGateway (A.zoneGateways.map ZoneGateway.connector)
  , danglingProblems .zoneGateway (A.connectors.map Connector.id)
      (A.zoneGateways.map ZoneGateway.connector)
  , duplicateProblems .scenarioThreshold (A.scenarioThresholds.map ScenarioThreshold.scenario)
  , danglingProblems .scenarioThreshold (A.scenarios.map Scenario.id)
      (A.scenarioThresholds.map ScenarioThreshold.scenario)
  , duplicateProblems .evidenceSource (A.evidenceSources.map EvidenceSource.id)
  , danglingProblems .assessment (A.evidenceSources.map EvidenceSource.id)
      (A.assessments.map Assessment.source)
  , invalidProvenanceValidationProblems A
  , duplicateProblems .decisionRecord (A.decisionRecords.map DecisionRecord.decision)
  , danglingProblems .decisionRecord (A.decisions.map Decision.id)
      (A.decisionRecords.map DecisionRecord.decision)
  , danglingProblems .decisionLink (A.decisions.map Decision.id)
      (A.decisionLinks.map DecisionLink.decision)
  , unknownDecisionTargetValidationProblems A
  , duplicateProblems .lifecycle (A.lifecycle.map LifecycleRecord.component)
  , danglingProblems .lifecycle A.components
      (A.lifecycle.map LifecycleRecord.component)
  , lifecycleReplacementValidationProblems A
  , duplicateProblems .migration (A.migrations.map Migration.id)
  , danglingProblems .migration A.components
      (A.migrations.map Migration.fromComponent ++ A.migrations.map Migration.toComponent)
  , selfMigrationValidationProblems A
  , duplicateProblems .waiver (A.waivers.map Waiver.id)
  , danglingProblems .waiver (A.principals.map Principal.id)
      (A.waivers.map Waiver.owner)
  , duplicateProblems .declassifier (A.declassifiers.map Declassifier.connector)
  , danglingProblems .declassifier (A.connectors.map Connector.id)
      (A.declassifiers.map Declassifier.connector)
  , danglingProblems .declassifier (A.principals.map Principal.id)
      (A.declassifiers.map Declassifier.approver)
  , duplicateProblems .connectorProtocol (A.connectorProtocols.map ConnectorProtocol.connector)
  , danglingProblems .connectorProtocol (A.connectors.map Connector.id)
      (A.connectorProtocols.map ConnectorProtocol.connector)
  , danglingProblems .connectorProtocol (A.connectors.map Connector.id)
      (A.connectorProtocols.filterMap ConnectorProtocol.compensatingConnector)
  , duplicateProblems .attester (A.attesters.map Attester.id)
  ]

/-- All structural validation problems, including kernel violations. -/
def architectureValidationProblems (A : Architecture) : List ValidationProblem :=
  (architectureValidationProblemLists A).flatten

def architectureValid (A : Architecture) : Bool :=
  (architectureValidationProblems A).isEmpty

theorem architectureValid_eq_true_iff (A : Architecture) :
    architectureValid A = true ↔ architectureValidationProblems A = [] := by
  simp [architectureValid]

/-- Proof-carrying wrapper for a validated architecture. -/
structure CheckedArchitecture where
  value : Architecture
  valid : architectureValidationProblems value = []

/-- Validate an architecture, returning structured problems on failure. -/
def checkArchitecture (A : Architecture) :
    Except (List ValidationProblem) CheckedArchitecture :=
  if h : architectureValidationProblems A = [] then
    .ok ⟨A, h⟩
  else
    .error (architectureValidationProblems A)

theorem checkArchitecture_ok_iff (A : Architecture) :
    (∃ c : CheckedArchitecture, checkArchitecture A = .ok c) ↔
      architectureValid A = true := by
  unfold checkArchitecture architectureValid
  by_cases h : architectureValidationProblems A = []
  · simp [h]
  · have hempty : (architectureValidationProblems A).isEmpty = false := by
      cases hp : architectureValidationProblems A with
      | nil => exact absurd hp h
      | cons _ _ => rfl
    simp [h, hempty]

theorem checkArchitecture_ok_sound {A : Architecture} {c : CheckedArchitecture}
    (h : checkArchitecture A = .ok c) :
    c.value = A ∧ architectureValidationProblems A = [] := by
  unfold checkArchitecture at h
  split at h
  · cases h
    exact ⟨rfl, by assumption⟩
  · simp at h

/-- A checked architecture satisfies the kernel. -/
theorem checkedArchitecture_kernelOk (c : CheckedArchitecture) :
    kernelOk c.value = true := by
  have hnoKernel : kernelViolations c.value = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro ax hax
    have hmem : ValidationProblem.kernelAxiom ax ∈
        architectureValidationProblems c.value := by
      unfold architectureValidationProblems
      rw [List.mem_flatten]
      refine ⟨(kernelViolations c.value).map ValidationProblem.kernelAxiom, ?_, ?_⟩
      · simp [architectureValidationProblemLists]
      · exact List.mem_map.2 ⟨ax, hax, rfl⟩
    rw [c.valid] at hmem
    simp at hmem
  exact (kernelOk_eq_true_iff c.value).2
    ((kernelViolations_eq_nil_iff c.value).1 hnoKernel)

def derivedSatisfiedGoals (A : Architecture) : List Id :=
  (A.goals.filter (fun g => goalSatisfied A g.id)).map Goal.id

def variantMismatches (S : TradeStudy) (v : OptionVariant) : List Id :=
  match optionById S v.optionId with
  | none => []
  | some o =>
      let derived := derivedSatisfiedGoals v.architecture
      ((o.satisfies.filter (fun gid => !derived.contains gid)) ++
        (derived.filter (fun gid => !o.satisfies.contains gid))).eraseDups

def duplicateVariantProblems (S : TradeStudy) : List TradeStudyProblem :=
  (duplicateIds (S.variants.map OptionVariant.optionId)).map .duplicateVariant

def unknownVariantProblems (S : TradeStudy) : List TradeStudyProblem :=
  S.variants.filterMap (fun v =>
    if (S.options.map DesignOption.id).contains v.optionId then none
    else some (.unknownVariant v.optionId))

def missingVariantProblems (S : TradeStudy) : List TradeStudyProblem :=
  if S.variants.isEmpty then []
  else (S.options.map DesignOption.id).filterMap (fun oid =>
    if S.variants.any (fun v => v.optionId == oid) then none
    else some (.missingVariant oid))

def variantArchitectureProblems (S : TradeStudy) : List TradeStudyProblem :=
  S.variants.flatMap (fun v =>
    (architectureValidationProblems v.architecture).map (.variantArchitecture v.optionId))

def variantMismatchProblems (S : TradeStudy) : List TradeStudyProblem :=
  S.variants.flatMap (fun v =>
    (variantMismatches S v).map (fun gid => .variantSatisfactionMismatch v.optionId gid))

def variantProblemLists (S : TradeStudy) : List (List TradeStudyProblem) :=
  [ duplicateVariantProblems S
  , unknownVariantProblems S
  , missingVariantProblems S
  , variantArchitectureProblems S
  , variantMismatchProblems S
  ]

def variantProblems (S : TradeStudy) : List TradeStudyProblem :=
  (variantProblemLists S).flatten

def architectureStudyProblems (S : TradeStudy) : List TradeStudyProblem :=
  (architectureValidationProblems S.architecture).map .architecture

def duplicateOptionProblems (S : TradeStudy) : List TradeStudyProblem :=
  (duplicateIds (S.options.map DesignOption.id)).map .duplicateOption

def optionGoalProblems (S : TradeStudy) : List TradeStudyProblem :=
  S.options.flatMap (fun o =>
    (duplicateIds o.satisfies).map (fun g => .duplicateSatisfiedGoal o.id g) ++
    (unknownIds (S.architecture.goals.map Goal.id) o.satisfies).map
      (fun g => .unknownSatisfiedGoal o.id g))

def chosenOptionProblems (S : TradeStudy) : List TradeStudyProblem :=
  match S.chosen with
  | none => []
  | some oid =>
      if (S.options.map DesignOption.id).contains oid then []
      else [.chosenNotFound oid]

def duplicateGoalWeightProblems (S : TradeStudy) : List TradeStudyProblem :=
  (duplicateIds (S.goalWeights.map GoalWeight.goal)).map .duplicateGoalWeight

def unknownGoalWeightProblems (S : TradeStudy) : List TradeStudyProblem :=
  (unknownIds (S.architecture.goals.map Goal.id)
      (S.goalWeights.map GoalWeight.goal)).map .unknownWeightedGoal

def duplicateWeightedOptionProblems (S : TradeStudy) : List TradeStudyProblem :=
  (duplicateIds (S.weightedOptions.map WeightedOption.optionId)).map
    .duplicateWeightedOption

def unknownWeightedOptionProblems (S : TradeStudy) : List TradeStudyProblem :=
  S.weightedOptions.filterMap (fun wo =>
    if (S.options.map DesignOption.id).contains wo.optionId then none
    else some (.unknownWeightedOption wo.optionId))

def weightedScoreProblems (S : TradeStudy) : List TradeStudyProblem :=
  S.weightedOptions.flatMap (fun wo =>
    (unknownIds (S.architecture.goals.map Goal.id)
        (wo.scores.map PartialScore.goal)).map (fun g => .unknownScoreGoal wo.optionId g) ++
    (duplicateIds (wo.scores.map PartialScore.goal)).map
      (fun g => TradeStudyProblem.invalidConstraint .duplicateScore g) ++
    (wo.scores.filterMap (fun sc =>
        if sc.high < sc.low then some (.invalidScoreInterval wo.optionId sc.goal)
        else none)))

def tradeStudyProblemLists (S : TradeStudy) : List (List TradeStudyProblem) :=
  [ architectureStudyProblems S
  , duplicateOptionProblems S
  , optionGoalProblems S
  , chosenOptionProblems S
  , duplicateGoalWeightProblems S
  , unknownGoalWeightProblems S
  , duplicateWeightedOptionProblems S
  , unknownWeightedOptionProblems S
  , weightedScoreProblems S
  , variantProblems S
  ]

def tradeStudyProblems (S : TradeStudy) : List TradeStudyProblem :=
  (tradeStudyProblemLists S).flatten

def tradeStudyWellFormed (S : TradeStudy) : Bool :=
  (tradeStudyProblems S).isEmpty

theorem tradeStudyWellFormed_eq_true_iff (S : TradeStudy) :
    tradeStudyWellFormed S = true ↔ tradeStudyProblems S = [] := by
  simp [tradeStudyWellFormed]

def TradeStudyWellFormed (S : TradeStudy) : Prop :=
  tradeStudyWellFormed S = true

structure CheckedTradeStudy where
  value : TradeStudy
  valid : tradeStudyProblems value = []

def checkTradeStudy (S : TradeStudy) :
    Except (List TradeStudyProblem) CheckedTradeStudy :=
  if h : tradeStudyProblems S = [] then
    .ok ⟨S, h⟩
  else
    .error (tradeStudyProblems S)

theorem checkTradeStudy_ok_iff (S : TradeStudy) :
    (∃ c : CheckedTradeStudy, checkTradeStudy S = .ok c) ↔
      TradeStudyWellFormed S := by
  unfold checkTradeStudy TradeStudyWellFormed tradeStudyWellFormed
  by_cases h : tradeStudyProblems S = []
  · simp [h]
  · have hempty : (tradeStudyProblems S).isEmpty = false := by
      cases hp : tradeStudyProblems S with
      | nil => exact absurd hp h
      | cons _ _ => rfl
    simp [h, hempty]

theorem checkTradeStudy_ok_sound {S : TradeStudy} {c : CheckedTradeStudy}
    (h : checkTradeStudy S = .ok c) :
    c.value = S ∧ tradeStudyProblems S = [] := by
  unfold checkTradeStudy at h
  split at h
  · cases h
    exact ⟨rfl, by assumption⟩
  · simp at h

end Architecture
