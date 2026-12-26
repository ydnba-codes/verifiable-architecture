import Architecture.Semantics.Validation
import Architecture.Specs.Evidence
import Architecture.Specs.Modules
import Architecture.Specs.Common

namespace Architecture

theorem mem_duplicateIds_iff (xs : List Id) (x : Id) :
    x ∈ duplicateIds xs ↔ x ∈ xs ∧ xs.count x > 1 := by
  unfold duplicateIds
  rw [List.mem_filter, List.mem_eraseDups]
  simp

theorem mem_unknownIds_iff (declared refs : List Id) (x : Id) :
    x ∈ unknownIds declared refs ↔ x ∈ refs ∧ x ∉ declared := by
  unfold unknownIds
  rw [List.mem_eraseDups, List.mem_filter]
  simp [List.contains_iff_mem]

theorem mem_duplicateProblems_iff (sort : EntitySort) (ids : List Id)
    (p : ValidationProblem) :
    p ∈ duplicateProblems sort ids ↔
      ∃ id, p = .duplicateEntity sort id ∧ id ∈ ids ∧ ids.count id > 1 := by
  unfold duplicateProblems
  rw [List.mem_map]
  constructor
  · rintro ⟨id, hid, rfl⟩
    exact ⟨id, rfl, (mem_duplicateIds_iff ids id).1 hid⟩
  · rintro ⟨id, rfl, hmem, hcount⟩
    exact ⟨id, (mem_duplicateIds_iff ids id).2 ⟨hmem, hcount⟩, rfl⟩

theorem mem_danglingProblems_iff (sort : EntitySort) (declared refs : List Id)
    (p : ValidationProblem) :
    p ∈ danglingProblems sort declared refs ↔
      ∃ id, p = .danglingReference sort id ∧
        id ∈ refs ∧ id ∉ declared := by
  unfold danglingProblems
  rw [List.mem_map]
  constructor
  · rintro ⟨id, hid, rfl⟩
    exact ⟨id, rfl, (mem_unknownIds_iff declared refs id).1 hid⟩
  · rintro ⟨id, rfl, hmem, hunKnown⟩
    exact ⟨id, (mem_unknownIds_iff declared refs id).2 ⟨hmem, hunKnown⟩, rfl⟩

def DecisionLinkTargetSpec (A : Architecture) (l : DecisionLink) : Prop :=
  match l.targetKind with
  | .component => l.target ∈ A.components
  | .goal => ∃ g ∈ A.goals, g.id = l.target
  | .store => ∃ s ∈ A.stores, s.id = l.target
  | .module_ => ∃ m ∈ A.modules, m.id = l.target
  | .scenario => ∃ sc ∈ A.scenarios, sc.id = l.target

theorem decisionLinkTargetExists_eq_true_iff (A : Architecture) (l : DecisionLink) :
    decisionLinkTargetExists A l = true ↔ DecisionLinkTargetSpec A l := by
  unfold decisionLinkTargetExists DecisionLinkTargetSpec
  cases l.targetKind with
  | component =>
      simp [List.contains_iff_mem]
  | goal =>
      simp [List.any_eq_true, beq_iff_eq]
  | store =>
      simp [List.any_eq_true, beq_iff_eq]
  | module_ =>
      simp [List.any_eq_true, beq_iff_eq]
  | scenario =>
      simp [List.any_eq_true, beq_iff_eq]

end Architecture

namespace Architecture

theorem mem_selfSeparationProblems_iff (A : Architecture) (p : ValidationProblem) :
    p ∈ selfSeparationValidationProblems A ↔
    ∃ r ∈ A.separationRequirements, r.first = r.second ∧
      p = .invalidConstraint .selfSeparation r.first := by
  unfold selfSeparationValidationProblems
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hsome⟩
    by_cases hb : (r.first == r.second) = true
    · have heq : r.first = r.second := beq_iff_eq.mp hb
      simp only [hb, ite_true, Option.some.injEq] at hsome
      exact ⟨r, hr, heq, hsome.symm⟩
    · have hfalse : (r.first == r.second) = false := by
        cases h : (r.first == r.second) <;> simp_all
      simp [hfalse] at hsome
  · rintro ⟨r, hr, heq, rfl⟩
    refine ⟨r, hr, ?_⟩
    have hb : (r.first == r.second) = true := by simpa [beq_iff_eq] using heq
    simp [hb]

theorem mem_selfMigrationProblems_iff (A : Architecture) (p : ValidationProblem) :
    p ∈ selfMigrationValidationProblems A ↔
    ∃ m ∈ A.migrations, m.fromComponent = m.toComponent ∧
      p = .invalidConstraint .selfMigration m.fromComponent := by
  unfold selfMigrationValidationProblems
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨m, hm, hsome⟩
    by_cases hb : (m.fromComponent == m.toComponent) = true
    · have heq : m.fromComponent = m.toComponent := beq_iff_eq.mp hb
      simp only [hb, ite_true, Option.some.injEq] at hsome
      exact ⟨m, hm, heq, hsome.symm⟩
    · have hfalse : (m.fromComponent == m.toComponent) = false := by
        cases h : (m.fromComponent == m.toComponent) <;> simp_all
      simp [hfalse] at hsome
  · rintro ⟨m, hm, heq, rfl⟩
    refine ⟨m, hm, ?_⟩
    have hb : (m.fromComponent == m.toComponent) = true := by simpa [beq_iff_eq] using heq
    simp [hb]

theorem mem_invalidProvenanceProblems_iff (A : Architecture) (p : ValidationProblem) :
    p ∈ invalidProvenanceValidationProblems A ↔
    ∃ a ∈ A.assessments, ¬ AssessmentProvenanceSpec A a ∧
      p = .invalidConstraint .invalidProvenance a.scenario := by
  unfold invalidProvenanceValidationProblems
  rw [List.mem_map]
  constructor
  · rintro ⟨a, haFilter, haMap⟩
    rw [List.mem_filter] at haFilter
    rcases haFilter with ⟨ha, hbad⟩
    have hnot : ¬ AssessmentProvenanceSpec A a := by
      intro hspec
      have htrue := (assessmentProvenanceValid_eq_true_iff A a).2 hspec
      simp [htrue] at hbad
    exact ⟨a, ha, hnot, haMap.symm⟩
  · rintro ⟨a, ha, hnot, rfl⟩
    refine ⟨a, ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨ha, ?_⟩
    cases hval : assessmentProvenanceValid A a with
    | false => rfl
    | true =>
        exfalso
        exact hnot ((assessmentProvenanceValid_eq_true_iff A a).1 hval)

theorem mem_invalidDecisionTargetProblems_iff (A : Architecture)
    (p : ValidationProblem) :
    p ∈ unknownDecisionTargetValidationProblems A ↔
    ∃ l ∈ A.decisionLinks, ¬ DecisionLinkTargetSpec A l ∧
      p = .invalidConstraint .unknownDecisionTarget l.target := by
  unfold unknownDecisionTargetValidationProblems
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, hsome⟩
    by_cases hok : decisionLinkTargetExists A l = true
    · rw [hok] at hsome
      simp at hsome
    · have hfalse : decisionLinkTargetExists A l = false := by
        cases hb : decisionLinkTargetExists A l <;> simp_all
      have hnot : ¬ DecisionLinkTargetSpec A l := by
        intro hspec
        exact hok ((decisionLinkTargetExists_eq_true_iff A l).2 hspec)
      rw [hfalse] at hsome
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hsome
      exact ⟨l, hl, hnot, hsome.symm⟩
  · rintro ⟨l, hl, hnot, rfl⟩
    refine ⟨l, hl, ?_⟩
    have hfalse : decisionLinkTargetExists A l = false := by
      cases hb : decisionLinkTargetExists A l with
      | false => rfl
      | true => exfalso; exact hnot ((decisionLinkTargetExists_eq_true_iff A l).1 hb)
    simp [hfalse]

theorem mem_lifecycleReplacementProblems_iff (A : Architecture)
    (p : ValidationProblem) :
    p ∈ lifecycleReplacementValidationProblems A ↔
    ∃ l ∈ A.lifecycle, ∃ c, l.replacedBy = some c ∧ c ∉ A.components ∧
      p = .danglingReference .lifecycle c := by
  unfold lifecycleReplacementValidationProblems
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨l, hl, hsome⟩
    cases hrep : l.replacedBy with
    | none => simp [hrep] at hsome
    | some c =>
        rw [hrep] at hsome
        dsimp only at hsome
        by_cases hcontains : A.components.contains c = true
        · rw [hcontains] at hsome
          simp at hsome
        · have hnotmem : c ∉ A.components := by
            intro hmem
            exact hcontains ((List.contains_iff_mem).2 hmem)
          have hfalse : A.components.contains c = false := by
            cases hb : A.components.contains c with
            | false => rfl
            | true => exact absurd hb hcontains
          rw [hfalse] at hsome
          simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hsome
          exact ⟨l, hl, c, hrep, hnotmem, hsome.symm⟩
  · rintro ⟨l, hl, c, hrep, hnotmem, rfl⟩
    refine ⟨l, hl, ?_⟩
    have hfalse : A.components.contains c = false := by
      cases hb : A.components.contains c with
      | false => rfl
      | true => exfalso; exact hnotmem ((List.contains_iff_mem).1 hb)
    rw [hrep]
    dsimp only
    rw [hfalse]
    simp

end Architecture

namespace Architecture

def DuplicateEntitySpec (A : Architecture) : EntitySort → Id → Prop
  | .principal, id =>
      id ∈ A.principals.map Principal.id ∧
        (A.principals.map Principal.id).count id > 1
  | .module_, id =>
      id ∈ A.modules.map Module.id ∧
        (A.modules.map Module.id).count id > 1
  | .layer, id =>
      id ∈ A.layers.map Layer.id ∧
        (A.layers.map Layer.id).count id > 1
  | .moduleLayer, id =>
      id ∈ A.moduleLayers.map ModuleLayer.module_ ∧
        (A.moduleLayers.map ModuleLayer.module_).count id > 1
  | .portContract, id =>
      id ∈ A.portContracts.map PortContract.port ∧
        (A.portContracts.map PortContract.port).count id > 1
  | .environment, id =>
      id ∈ A.environments.map Environment.id ∧
        (A.environments.map Environment.id).count id > 1
  | .environmentUnit, id =>
      id ∈ A.environmentUnits.map EnvironmentUnit.unit ∧
        (A.environmentUnits.map EnvironmentUnit.unit).count id > 1
  | .failureDomain, id =>
      id ∈ A.failureDomains.map FailureDomain.id ∧
        (A.failureDomains.map FailureDomain.id).count id > 1
  | .unitDomain, id =>
      id ∈ A.unitDomains.map UnitDomain.unit ∧
        (A.unitDomains.map UnitDomain.unit).count id > 1
  | .replicaPolicy, id =>
      id ∈ A.replicaPolicies.map ComponentReplicaPolicy.component ∧
        (A.replicaPolicies.map ComponentReplicaPolicy.component).count id > 1
  | .trustZone, id =>
      id ∈ A.trustZones.map TrustZone.id ∧
        (A.trustZones.map TrustZone.id).count id > 1
  | .componentZone, id =>
      id ∈ A.componentZones.map ComponentZone.component ∧
        (A.componentZones.map ComponentZone.component).count id > 1
  | .storeClassification, id =>
      id ∈ A.dataClassifications.map StoreClassification.store ∧
        (A.dataClassifications.map StoreClassification.store).count id > 1
  | .componentClearance, id =>
      id ∈ A.componentClearances.map ComponentClearance.component ∧
        (A.componentClearances.map ComponentClearance.component).count id > 1
  | .zoneGateway, id =>
      id ∈ A.zoneGateways.map ZoneGateway.connector ∧
        (A.zoneGateways.map ZoneGateway.connector).count id > 1
  | .scenarioThreshold, id =>
      id ∈ A.scenarioThresholds.map ScenarioThreshold.scenario ∧
        (A.scenarioThresholds.map ScenarioThreshold.scenario).count id > 1
  | .evidenceSource, id =>
      id ∈ A.evidenceSources.map EvidenceSource.id ∧
        (A.evidenceSources.map EvidenceSource.id).count id > 1
  | .decisionRecord, id =>
      id ∈ A.decisionRecords.map DecisionRecord.decision ∧
        (A.decisionRecords.map DecisionRecord.decision).count id > 1
  | .lifecycle, id =>
      id ∈ A.lifecycle.map LifecycleRecord.component ∧
        (A.lifecycle.map LifecycleRecord.component).count id > 1
  | .migration, id =>
      id ∈ A.migrations.map Migration.id ∧
        (A.migrations.map Migration.id).count id > 1
  | .waiver, id =>
      id ∈ A.waivers.map Waiver.id ∧
        (A.waivers.map Waiver.id).count id > 1
  | .declassifier, id =>
      id ∈ A.declassifiers.map Declassifier.connector ∧
        (A.declassifiers.map Declassifier.connector).count id > 1
  | .connectorProtocol, id =>
      id ∈ A.connectorProtocols.map ConnectorProtocol.connector ∧
        (A.connectorProtocols.map ConnectorProtocol.connector).count id > 1
  | .attester, id =>
      id ∈ A.attesters.map Attester.id ∧
        (A.attesters.map Attester.id).count id > 1
  | _, _ => False

def DanglingReferenceSpec (A : Architecture) : EntitySort → Id → Prop
  | .module_, id =>
      id ∈ (A.moduleDependencies.map ModuleDependency.source ++
        A.moduleDependencies.map ModuleDependency.target) ∧
        id ∉ A.modules.map Module.id
  | .moduleLayer, id =>
      id ∈ A.moduleLayers.map ModuleLayer.module_ ∧
        id ∉ A.modules.map Module.id
  | .layer, id =>
      id ∈ A.moduleLayers.map ModuleLayer.layer ∧
        id ∉ A.layers.map Layer.id
  | .portContract, id =>
      id ∈ A.portContracts.map PortContract.port ∧
        id ∉ A.ports.map Port.id
  | .environmentUnit, id =>
      id ∈ A.environmentUnits.map EnvironmentUnit.unit ∧
        id ∉ A.deploymentUnits
  | .environment, id =>
      id ∈ A.environmentUnits.map EnvironmentUnit.environment ∧
        id ∉ A.environments.map Environment.id
  | .unitDomain, id =>
      id ∈ A.unitDomains.map UnitDomain.unit ∧
        id ∉ A.deploymentUnits
  | .failureDomain, id =>
      id ∈ A.unitDomains.map UnitDomain.domain ∧
        id ∉ A.failureDomains.map FailureDomain.id
  | .replicaPolicy, id =>
      id ∈ A.replicaPolicies.map ComponentReplicaPolicy.component ∧
        id ∉ A.components
  | .separationRequirement, id =>
      id ∈ (A.separationRequirements.map SeparationRequirement.first ++
        A.separationRequirements.map SeparationRequirement.second) ∧
        id ∉ A.components
  | .componentZone, id =>
      id ∈ A.componentZones.map ComponentZone.component ∧
        id ∉ A.components
  | .trustZone, id =>
      id ∈ A.componentZones.map ComponentZone.zone ∧
        id ∉ A.trustZones.map TrustZone.id
  | .storeClassification, id =>
      id ∈ A.dataClassifications.map StoreClassification.store ∧
        id ∉ A.stores.map DataStore.id
  | .componentClearance, id =>
      id ∈ A.componentClearances.map ComponentClearance.component ∧
        id ∉ A.components
  | .zoneGateway, id =>
      id ∈ A.zoneGateways.map ZoneGateway.connector ∧
        id ∉ A.connectors.map Connector.id
  | .scenarioThreshold, id =>
      id ∈ A.scenarioThresholds.map ScenarioThreshold.scenario ∧
        id ∉ A.scenarios.map Scenario.id
  | .assessment, id =>
      id ∈ A.assessments.map Assessment.source ∧
        id ∉ A.evidenceSources.map EvidenceSource.id
  | .decisionRecord, id =>
      id ∈ A.decisionRecords.map DecisionRecord.decision ∧
        id ∉ A.decisions.map Decision.id
  | .decisionLink, id =>
      id ∈ A.decisionLinks.map DecisionLink.decision ∧
        id ∉ A.decisions.map Decision.id
  | .lifecycle, id =>
      (id ∈ A.lifecycle.map LifecycleRecord.component ∧ id ∉ A.components) ∨
        ∃ l ∈ A.lifecycle, l.replacedBy = some id ∧ id ∉ A.components
  | .migration, id =>
      id ∈ (A.migrations.map Migration.fromComponent ++
        A.migrations.map Migration.toComponent) ∧
        id ∉ A.components
  | .waiver, id =>
      id ∈ A.waivers.map Waiver.owner ∧
        id ∉ A.principals.map Principal.id
  | .declassifier, id =>
      (id ∈ A.declassifiers.map Declassifier.connector ∧
          id ∉ A.connectors.map Connector.id) ∨
        (id ∈ A.declassifiers.map Declassifier.approver ∧
          id ∉ A.principals.map Principal.id)
  | .connectorProtocol, id =>
      (id ∈ A.connectorProtocols.map ConnectorProtocol.connector ∧
          id ∉ A.connectors.map Connector.id) ∨
        (id ∈ A.connectorProtocols.filterMap ConnectorProtocol.compensatingConnector ∧
          id ∉ A.connectors.map Connector.id)
  | _, _ => False

def InvalidConstraintSpec (A : Architecture) : ConstraintCode → Id → Prop
  | .selfSeparation, subject =>
      ∃ r ∈ A.separationRequirements, r.first = r.second ∧ subject = r.first
  | .selfMigration, subject =>
      ∃ m ∈ A.migrations, m.fromComponent = m.toComponent ∧
        subject = m.fromComponent
  | .unknownDecisionTarget, subject =>
      ∃ l ∈ A.decisionLinks, ¬ DecisionLinkTargetSpec A l ∧ subject = l.target
  | .invalidProvenance, subject =>
      ∃ a ∈ A.assessments, ¬ AssessmentProvenanceSpec A a ∧
        subject = a.scenario
  | _, _ => False

def ValidationProblemSpec (A : Architecture) : ValidationProblem → Prop
  | .kernelAxiom ax => ax ∈ kernelAxioms ∧ ¬ Holds ax A
  | .duplicateEntity sort id => DuplicateEntitySpec A sort id
  | .danglingReference sort id => DanglingReferenceSpec A sort id
  | .invalidConstraint code subject => InvalidConstraintSpec A code subject

theorem mem_kernelValidationProblems_iff (A : Architecture) (p : ValidationProblem) :
    p ∈ (kernelViolations A).map ValidationProblem.kernelAxiom ↔
      ∃ ax, p = .kernelAxiom ax ∧ ax ∈ kernelAxioms ∧ ¬ Holds ax A := by
  rw [List.mem_map]
  constructor
  · rintro ⟨ax, hax, rfl⟩
    exact ⟨ax, rfl, (mem_kernelViolations).1 hax⟩
  · rintro ⟨ax, rfl, hspec⟩
    exact ⟨ax, (mem_kernelViolations).2 hspec, rfl⟩

end Architecture

namespace Architecture

set_option maxHeartbeats 2000000 in
theorem mem_architectureValidationProblems_iff (A : Architecture)
    (p : ValidationProblem) :
    p ∈ architectureValidationProblems A ↔ ValidationProblemSpec A p := by
  cases p with
  | kernelAxiom ax =>
      simp [-List.mem_filterMap, architectureValidationProblems,
        architectureValidationProblemLists, ValidationProblemSpec,
        mem_kernelValidationProblems_iff, mem_duplicateProblems_iff,
        mem_danglingProblems_iff, mem_selfSeparationProblems_iff,
        mem_selfMigrationProblems_iff, mem_invalidProvenanceProblems_iff,
        mem_invalidDecisionTargetProblems_iff, mem_lifecycleReplacementProblems_iff]
  | duplicateEntity sort id =>
      cases sort <;>
        simp [-List.mem_filterMap, architectureValidationProblems,
          architectureValidationProblemLists, ValidationProblemSpec,
          DuplicateEntitySpec, mem_kernelValidationProblems_iff,
          mem_duplicateProblems_iff, mem_danglingProblems_iff,
          mem_selfSeparationProblems_iff, mem_selfMigrationProblems_iff,
          mem_invalidProvenanceProblems_iff, mem_invalidDecisionTargetProblems_iff,
          mem_lifecycleReplacementProblems_iff]
  | danglingReference sort id =>
      cases sort <;>
        simp [-List.mem_filterMap, architectureValidationProblems,
          architectureValidationProblemLists, ValidationProblemSpec,
          DanglingReferenceSpec, mem_kernelValidationProblems_iff,
          mem_duplicateProblems_iff, mem_danglingProblems_iff,
          mem_selfSeparationProblems_iff, mem_selfMigrationProblems_iff,
          mem_invalidProvenanceProblems_iff, mem_invalidDecisionTargetProblems_iff,
          mem_lifecycleReplacementProblems_iff]
  | invalidConstraint code subject =>
      cases code <;>
        simp [-List.mem_filterMap, architectureValidationProblems,
          architectureValidationProblemLists, ValidationProblemSpec,
          InvalidConstraintSpec, mem_kernelValidationProblems_iff,
          mem_duplicateProblems_iff, mem_danglingProblems_iff,
          mem_selfSeparationProblems_iff, mem_selfMigrationProblems_iff,
          mem_invalidProvenanceProblems_iff, mem_invalidDecisionTargetProblems_iff,
          mem_lifecycleReplacementProblems_iff]

end Architecture

namespace Architecture

theorem architectureValidationProblems_eq_nil_iff (A : Architecture) :
    architectureValidationProblems A = [] ↔
      ∀ p, ¬ ValidationProblemSpec A p := by
  constructor
  · intro h p hspec
    have hmem := (mem_architectureValidationProblems_iff A p).2 hspec
    rw [h] at hmem
    simp at hmem
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hmem
    exact h p ((mem_architectureValidationProblems_iff A p).1 hmem)

theorem architectureValid_eq_true_iff_spec (A : Architecture) :
    architectureValid A = true ↔ ∀ p, ¬ ValidationProblemSpec A p := by
  rw [architectureValid_eq_true_iff, architectureValidationProblems_eq_nil_iff]

end Architecture

namespace Architecture

def OptionByIdLookup (S : TradeStudy) (oid : Id) : Option DesignOption → Prop
  | some o => FirstWhere (fun x : DesignOption => x.id = oid) S.options o
  | none => FirstMatch (fun x : DesignOption => x.id = oid) S.options none

theorem optionById_eq_iff (S : TradeStudy) (oid : Id) (o : Option DesignOption) :
    optionById S oid = o ↔ OptionByIdLookup S oid o := by
  unfold optionById OptionByIdLookup
  cases o with
  | none =>
      rw [find?_eq_none_iff_firstMatch]
      simp [FirstMatch, beq_iff_eq]
  | some o =>
      rw [find?_eq_some_iff_firstWhere]
      simp [beq_iff_eq]

theorem goalSatisfied_eq_true_iff (A : Architecture) (gid : Id) :
    goalSatisfied A gid = true ↔ GoalSatisfied A gid := by
  unfold goalSatisfied GoalSatisfied
  rw [beq_iff_eq]

theorem mem_derivedSatisfiedGoals_iff (A : Architecture) (gid : Id) :
    gid ∈ derivedSatisfiedGoals A ↔
      ∃ g ∈ A.goals, g.id = gid ∧ GoalSatisfied A g.id := by
  unfold derivedSatisfiedGoals
  rw [List.mem_map]
  constructor
  · rintro ⟨g, hgFilter, hgid⟩
    rw [List.mem_filter] at hgFilter
    rcases hgFilter with ⟨hg, hsat⟩
    exact ⟨g, hg, hgid, (goalSatisfied_eq_true_iff A g.id).1 hsat⟩
  · rintro ⟨g, hg, hgid, hsat⟩
    refine ⟨g, ?_, hgid⟩
    rw [List.mem_filter]
    exact ⟨hg, (goalSatisfied_eq_true_iff A g.id).2 hsat⟩

def VariantMismatchSpec (S : TradeStudy) (v : OptionVariant) (gid : Id) : Prop :=
  ∃ o : DesignOption,
    OptionByIdLookup S v.optionId (some o) ∧
      ((gid ∈ o.satisfies ∧
          ¬ ∃ g ∈ v.architecture.goals, g.id = gid ∧
            GoalSatisfied v.architecture g.id) ∨
        (gid ∉ o.satisfies ∧
          ∃ g ∈ v.architecture.goals, g.id = gid ∧
            GoalSatisfied v.architecture g.id))

theorem mem_variantMismatches_iff (S : TradeStudy) (v : OptionVariant) (gid : Id) :
    gid ∈ variantMismatches S v ↔ VariantMismatchSpec S v gid := by
  unfold variantMismatches VariantMismatchSpec
  cases hopt : optionById S v.optionId with
  | none =>
      simp only [hopt]
      constructor
      · intro h; simp at h
      · rintro ⟨o, hlookup, _⟩
        have hfunc := (optionById_eq_iff S v.optionId (some o)).2 hlookup
        rw [hopt] at hfunc
        simp at hfunc
  | some o =>
      simp only [hopt]
      rw [List.mem_eraseDups, List.mem_append]
      have hlookupO : OptionByIdLookup S v.optionId (some o) :=
        (optionById_eq_iff S v.optionId (some o)).1 hopt
      constructor
      · intro h
        rcases h with h | h
        · rw [List.mem_filter] at h
          rcases h with ⟨hSat, hNotDerived⟩
          have hnotspec : ¬ ∃ g ∈ v.architecture.goals,
              g.id = gid ∧ GoalSatisfied v.architecture g.id := by
            intro hspec
            have hmem := (mem_derivedSatisfiedGoals_iff v.architecture gid).2 hspec
            have hcontains : (derivedSatisfiedGoals v.architecture).contains gid = true :=
              (List.contains_iff_mem).2 hmem
            simp [hcontains] at hNotDerived
            exact hNotDerived hmem
          exact ⟨o, hlookupO, Or.inl ⟨hSat, hnotspec⟩⟩
        · rw [List.mem_filter] at h
          rcases h with ⟨hDerived, hNotSatisfies⟩
          have hnotmem : gid ∉ o.satisfies := by
            intro hmem
            have hcontains : o.satisfies.contains gid = true :=
              (List.contains_iff_mem).2 hmem
            simp [hcontains] at hNotSatisfies
            exact hNotSatisfies hmem
          have hspec := (mem_derivedSatisfiedGoals_iff v.architecture gid).1 hDerived
          exact ⟨o, hlookupO, Or.inr ⟨hnotmem, hspec⟩⟩
      · rintro ⟨o', hlookup', hcond⟩
        have hoEq : o' = o := by
          have hfunc := (optionById_eq_iff S v.optionId (some o')).2 hlookup'
          rw [hopt] at hfunc
          exact (Option.some.inj hfunc).symm
        subst o'
        rcases hcond with ⟨hSat, hnotspec⟩ | ⟨hnotmem, hspec⟩
        · left
          rw [List.mem_filter]
          refine ⟨hSat, ?_⟩
          have hcontainsFalse : (derivedSatisfiedGoals v.architecture).contains gid = false := by
            cases hb : (derivedSatisfiedGoals v.architecture).contains gid with
            | false => rfl
            | true =>
                exfalso
                have hmem := (List.contains_iff_mem).1 hb
                exact hnotspec ((mem_derivedSatisfiedGoals_iff v.architecture gid).1 hmem)
          rw [hcontainsFalse]
          rfl
        · right
          rw [List.mem_filter]
          refine ⟨(mem_derivedSatisfiedGoals_iff v.architecture gid).2 hspec, ?_⟩
          have hcontainsFalse : o.satisfies.contains gid = false := by
            cases hb : o.satisfies.contains gid with
            | false => rfl
            | true => exfalso; exact hnotmem ((List.contains_iff_mem).1 hb)
          rw [hcontainsFalse]
          rfl

end Architecture

namespace Architecture

theorem mem_architectureStudyProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ architectureStudyProblems S ↔
      ∃ prob, p = .architecture prob ∧ ValidationProblemSpec S.architecture prob := by
  unfold architectureStudyProblems
  rw [List.mem_map]
  constructor
  · rintro ⟨prob, hprob, rfl⟩
    exact ⟨prob, rfl, (mem_architectureValidationProblems_iff S.architecture prob).1 hprob⟩
  · rintro ⟨prob, rfl, hspec⟩
    exact ⟨prob, (mem_architectureValidationProblems_iff S.architecture prob).2 hspec, rfl⟩

theorem mem_duplicateOptionProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ duplicateOptionProblems S ↔
      ∃ id, p = .duplicateOption id ∧
        id ∈ S.options.map DesignOption.id ∧
          (S.options.map DesignOption.id).count id > 1 := by
  unfold duplicateOptionProblems
  rw [List.mem_map]
  constructor
  · rintro ⟨id, hid, rfl⟩
    exact ⟨id, rfl, (mem_duplicateIds_iff _ id).1 hid⟩
  · rintro ⟨id, rfl, hmem, hcnt⟩
    exact ⟨id, (mem_duplicateIds_iff _ id).2 ⟨hmem, hcnt⟩, rfl⟩

theorem mem_optionGoalProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ optionGoalProblems S ↔
      ∃ o ∈ S.options,
        ((∃ g, p = .duplicateSatisfiedGoal o.id g ∧
            g ∈ o.satisfies ∧ o.satisfies.count g > 1) ∨
          (∃ g, p = .unknownSatisfiedGoal o.id g ∧
            g ∈ o.satisfies ∧ g ∉ S.architecture.goals.map Goal.id)) := by
  unfold optionGoalProblems
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨o, ho, hmem⟩
    rw [List.mem_append, List.mem_map, List.mem_map] at hmem
    rcases hmem with hdup | hunk
    · rcases hdup with ⟨g, hg, rfl⟩
      exact ⟨o, ho, Or.inl ⟨g, rfl, (mem_duplicateIds_iff _ g).1 hg⟩⟩
    · rcases hunk with ⟨g, hg, rfl⟩
      exact ⟨o, ho, Or.inr ⟨g, rfl, (mem_unknownIds_iff _ _ g).1 hg⟩⟩
  · rintro ⟨o, ho, ⟨g, rfl, hg, hcnt⟩ | ⟨g, rfl, hg, hmissing⟩⟩
    · refine ⟨o, ho, ?_⟩
      rw [List.mem_append]
      left
      rw [List.mem_map]
      exact ⟨g, (mem_duplicateIds_iff _ g).2 ⟨hg, hcnt⟩, rfl⟩
    · refine ⟨o, ho, ?_⟩
      rw [List.mem_append]
      right
      rw [List.mem_map]
      exact ⟨g, (mem_unknownIds_iff _ _ g).2 ⟨hg, hmissing⟩, rfl⟩

theorem mem_chosenOptionProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ chosenOptionProblems S ↔
      ∃ id, S.chosen = some id ∧ id ∉ S.options.map DesignOption.id ∧
        p = .chosenNotFound id := by
  unfold chosenOptionProblems
  cases hch : S.chosen with
  | none =>
      simp [hch]
  | some oid =>
      dsimp only
      by_cases hmem : oid ∈ S.options.map DesignOption.id
      · have htrue : (S.options.map DesignOption.id).contains oid = true :=
          (List.contains_iff_mem).2 hmem
        have hLnot : p ∉ (if (S.options.map DesignOption.id).contains oid then
            ([] : List TradeStudyProblem) else [.chosenNotFound oid]) := by
          rw [htrue]
          simp
        constructor
        · intro hp
          exact absurd hp hLnot
        · rintro ⟨id, hidch, hidnot, hp⟩
          have hid : oid = id := Option.some.inj hidch
          cases hid
          exact absurd hmem hidnot
      · have hfalse : (S.options.map DesignOption.id).contains oid = false := by
          cases hb : (S.options.map DesignOption.id).contains oid with
          | false => rfl
          | true => exact absurd ((List.contains_iff_mem).1 hb) hmem
        constructor
        · intro hp
          rw [hfalse] at hp
          simp only [Bool.false_eq_true, ite_false, List.mem_singleton] at hp
          exact ⟨oid, rfl, hmem, hp⟩
        · rintro ⟨id, hidch, hidnot, hp⟩
          have hid : oid = id := Option.some.inj hidch
          cases hid
          rw [hfalse]
          simp only [Bool.false_eq_true, ite_false, List.mem_singleton]
          exact hp

theorem mem_duplicateGoalWeightProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ duplicateGoalWeightProblems S ↔
      ∃ goal, p = .duplicateGoalWeight goal ∧
        goal ∈ S.goalWeights.map GoalWeight.goal ∧
          (S.goalWeights.map GoalWeight.goal).count goal > 1 := by
  unfold duplicateGoalWeightProblems
  rw [List.mem_map]
  constructor
  · rintro ⟨goal, hgoal, rfl⟩
    exact ⟨goal, rfl, (mem_duplicateIds_iff _ goal).1 hgoal⟩
  · rintro ⟨goal, rfl, hmem, hcnt⟩
    exact ⟨goal, (mem_duplicateIds_iff _ goal).2 ⟨hmem, hcnt⟩, rfl⟩

theorem mem_unknownGoalWeightProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ unknownGoalWeightProblems S ↔
      ∃ goal, p = .unknownWeightedGoal goal ∧
        goal ∈ S.goalWeights.map GoalWeight.goal ∧
          goal ∉ S.architecture.goals.map Goal.id := by
  unfold unknownGoalWeightProblems
  rw [List.mem_map]
  constructor
  · rintro ⟨goal, hgoal, rfl⟩
    exact ⟨goal, rfl, (mem_unknownIds_iff _ _ goal).1 hgoal⟩
  · rintro ⟨goal, rfl, hmem, hmissing⟩
    exact ⟨goal, (mem_unknownIds_iff _ _ goal).2 ⟨hmem, hmissing⟩, rfl⟩

end Architecture

namespace Architecture

theorem mem_duplicateWeightedOptionProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ duplicateWeightedOptionProblems S ↔
      ∃ oid, p = .duplicateWeightedOption oid ∧
        oid ∈ S.weightedOptions.map WeightedOption.optionId ∧
          (S.weightedOptions.map WeightedOption.optionId).count oid > 1 := by
  unfold duplicateWeightedOptionProblems
  rw [List.mem_map]
  constructor
  · rintro ⟨oid, hoid, rfl⟩
    exact ⟨oid, rfl, (mem_duplicateIds_iff _ oid).1 hoid⟩
  · rintro ⟨oid, rfl, hmem, hcnt⟩
    exact ⟨oid, (mem_duplicateIds_iff _ oid).2 ⟨hmem, hcnt⟩, rfl⟩

theorem mem_unknownWeightedOptionProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ unknownWeightedOptionProblems S ↔
      ∃ wo ∈ S.weightedOptions,
        wo.optionId ∉ S.options.map DesignOption.id ∧
          p = .unknownWeightedOption wo.optionId := by
  unfold unknownWeightedOptionProblems
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨wo, hwo, hsome⟩
    by_cases hb : (S.options.map DesignOption.id).contains wo.optionId = true
    · rw [hb] at hsome
      simp at hsome
    · have hnotmem : wo.optionId ∉ S.options.map DesignOption.id := by
        intro hmem
        exact hb ((List.contains_iff_mem).2 hmem)
      have hfalse : (S.options.map DesignOption.id).contains wo.optionId = false := by
        cases hv : (S.options.map DesignOption.id).contains wo.optionId with
        | false => rfl
        | true => exact absurd hv hb
      rw [hfalse] at hsome
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hsome
      exact ⟨wo, hwo, hnotmem, hsome.symm⟩
  · rintro ⟨wo, hwo, hnotmem, rfl⟩
    refine ⟨wo, hwo, ?_⟩
    have hfalse : (S.options.map DesignOption.id).contains wo.optionId = false := by
      cases hv : (S.options.map DesignOption.id).contains wo.optionId with
      | false => rfl
      | true => exfalso; exact hnotmem ((List.contains_iff_mem).1 hv)
    rw [hfalse]
    simp

theorem mem_weightedScoreProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ weightedScoreProblems S ↔
      ∃ wo ∈ S.weightedOptions,
        ((∃ g, p = .unknownScoreGoal wo.optionId g ∧
            g ∈ wo.scores.map PartialScore.goal ∧
              g ∉ S.architecture.goals.map Goal.id) ∨
          (∃ g, p = .invalidConstraint .duplicateScore g ∧
            g ∈ wo.scores.map PartialScore.goal ∧
              (wo.scores.map PartialScore.goal).count g > 1) ∨
          (∃ sc ∈ wo.scores,
            p = .invalidScoreInterval wo.optionId sc.goal ∧ sc.high < sc.low)) := by
  unfold weightedScoreProblems
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨wo, hwo, hmem⟩
    simp only [List.mem_append] at hmem
    rcases hmem with (hunk | hdup) | hinterval
    · rw [List.mem_map] at hunk
      rcases hunk with ⟨g, hg, rfl⟩
      exact ⟨wo, hwo, Or.inl ⟨g, rfl, (mem_unknownIds_iff _ _ g).1 hg⟩⟩
    · rw [List.mem_map] at hdup
      rcases hdup with ⟨g, hg, rfl⟩
      exact ⟨wo, hwo, Or.inr (Or.inl ⟨g, rfl, (mem_duplicateIds_iff _ g).1 hg⟩)⟩
    · rw [List.mem_filterMap] at hinterval
      rcases hinterval with ⟨sc, hsc, hsome⟩
      by_cases hlt : sc.high < sc.low
      · rw [ite_eq_left hlt] at hsome
        simp only [Option.some.injEq] at hsome
        exact ⟨wo, hwo, Or.inr (Or.inr ⟨sc, hsc, hsome.symm, hlt⟩)⟩
      · rw [ite_eq_right hlt] at hsome
        simp at hsome
  · rintro ⟨wo, hwo, hunk | hdup | hint⟩
    · rcases hunk with ⟨g, rfl, hg, hmiss⟩
      refine ⟨wo, hwo, ?_⟩
      simp only [List.mem_append]
      left; left
      rw [List.mem_map]
      exact ⟨g, (mem_unknownIds_iff _ _ g).2 ⟨hg, hmiss⟩, rfl⟩
    · rcases hdup with ⟨g, rfl, hg, hcnt⟩
      refine ⟨wo, hwo, ?_⟩
      simp only [List.mem_append]
      left; right
      rw [List.mem_map]
      exact ⟨g, (mem_duplicateIds_iff _ g).2 ⟨hg, hcnt⟩, rfl⟩
    · rcases hint with ⟨sc, hsc, rfl, hlt⟩
      refine ⟨wo, hwo, ?_⟩
      simp only [List.mem_append]
      right
      rw [List.mem_filterMap]
      refine ⟨sc, hsc, ?_⟩
      simp [hlt]

end Architecture

namespace Architecture

theorem mem_duplicateVariantProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ duplicateVariantProblems S ↔
      ∃ id, p = .duplicateVariant id ∧
        id ∈ S.variants.map OptionVariant.optionId ∧
          (S.variants.map OptionVariant.optionId).count id > 1 := by
  unfold duplicateVariantProblems
  rw [List.mem_map]
  constructor
  · rintro ⟨id, hid, rfl⟩
    exact ⟨id, rfl, (mem_duplicateIds_iff _ id).1 hid⟩
  · rintro ⟨id, rfl, hmem, hcnt⟩
    exact ⟨id, (mem_duplicateIds_iff _ id).2 ⟨hmem, hcnt⟩, rfl⟩

theorem mem_unknownVariantProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ unknownVariantProblems S ↔
      ∃ v ∈ S.variants,
        v.optionId ∉ S.options.map DesignOption.id ∧
          p = .unknownVariant v.optionId := by
  unfold unknownVariantProblems
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v, hv, hsome⟩
    by_cases hb : (S.options.map DesignOption.id).contains v.optionId = true
    · rw [hb] at hsome; simp at hsome
    · have hnotmem : v.optionId ∉ S.options.map DesignOption.id := by
        intro hmem; exact hb ((List.contains_iff_mem).2 hmem)
      have hfalse : (S.options.map DesignOption.id).contains v.optionId = false := by
        cases hv' : (S.options.map DesignOption.id).contains v.optionId with
        | false => rfl
        | true => exact absurd hv' hb
      rw [hfalse] at hsome
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hsome
      exact ⟨v, hv, hnotmem, hsome.symm⟩
  · rintro ⟨v, hv, hnotmem, rfl⟩
    refine ⟨v, hv, ?_⟩
    have hfalse : (S.options.map DesignOption.id).contains v.optionId = false := by
      cases hb : (S.options.map DesignOption.id).contains v.optionId with
      | false => rfl
      | true => exfalso; exact hnotmem ((List.contains_iff_mem).1 hb)
    rw [hfalse]
    simp

theorem mem_missingVariantProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ missingVariantProblems S ↔
      S.variants ≠ [] ∧ ∃ id ∈ S.options.map DesignOption.id,
        (¬ ∃ v ∈ S.variants, v.optionId = id) ∧ p = .missingVariant id := by
  unfold missingVariantProblems
  by_cases hempty : S.variants = []
  · simp [hempty]
  · have hne : S.variants ≠ [] := hempty
    rw [if_neg (by simpa using hempty)]
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨id, hid, hsome⟩
      by_cases hb : S.variants.any (fun v => v.optionId == id) = true
      · rw [hb] at hsome; simp at hsome
      · have hno : ¬ ∃ v ∈ S.variants, v.optionId = id := by
          rintro ⟨v, hv, hvid⟩
          have hany : S.variants.any (fun v => v.optionId == id) = true := by
            rw [List.any_eq_true]
            refine ⟨v, hv, ?_⟩
            simp [hvid]
          exact hb hany
        have hfalse : S.variants.any (fun v => v.optionId == id) = false := by
          cases hv : S.variants.any (fun v => v.optionId == id) with
          | false => rfl
          | true => exact absurd hv hb
        rw [hfalse] at hsome
        simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hsome
        exact ⟨hne, id, hid, hno, hsome.symm⟩
    · rintro ⟨_, id, hid, hno, rfl⟩
      refine ⟨id, hid, ?_⟩
      have hfalse : S.variants.any (fun v => v.optionId == id) = false := by
        cases hb : S.variants.any (fun v => v.optionId == id) with
        | false => rfl
        | true =>
            exfalso
            rw [List.any_eq_true] at hb
            rcases hb with ⟨v, hv, hvbeq⟩
            simp only [beq_iff_eq] at hvbeq
            exact hno ⟨v, hv, hvbeq⟩
      rw [hfalse]
      simp

theorem mem_variantArchitectureProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ variantArchitectureProblems S ↔
      ∃ v ∈ S.variants, ∃ prob,
        p = .variantArchitecture v.optionId prob ∧
          ValidationProblemSpec v.architecture prob := by
  unfold variantArchitectureProblems
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, hmem⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨prob, hprob, rfl⟩
    exact ⟨v, hv, prob, rfl, (mem_architectureValidationProblems_iff _ prob).1 hprob⟩
  · rintro ⟨v, hv, prob, rfl, hspec⟩
    refine ⟨v, hv, ?_⟩
    rw [List.mem_map]
    exact ⟨prob, (mem_architectureValidationProblems_iff _ prob).2 hspec, rfl⟩

theorem mem_variantMismatchProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ variantMismatchProblems S ↔
      ∃ v ∈ S.variants, ∃ gid,
        p = .variantSatisfactionMismatch v.optionId gid ∧
          VariantMismatchSpec S v gid := by
  unfold variantMismatchProblems
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, hmem⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨gid, hgid, rfl⟩
    exact ⟨v, hv, gid, rfl, (mem_variantMismatches_iff S v gid).1 hgid⟩
  · rintro ⟨v, hv, gid, rfl, hspec⟩
    refine ⟨v, hv, ?_⟩
    rw [List.mem_map]
    exact ⟨gid, (mem_variantMismatches_iff S v gid).2 hspec, rfl⟩

end Architecture

namespace Architecture

def VariantProblemSpec (S : TradeStudy) (p : TradeStudyProblem) : Prop :=
  (∃ id, p = .duplicateVariant id ∧
      id ∈ S.variants.map OptionVariant.optionId ∧
        (S.variants.map OptionVariant.optionId).count id > 1) ∨
    (∃ v ∈ S.variants, v.optionId ∉ S.options.map DesignOption.id ∧
      p = .unknownVariant v.optionId) ∨
    (S.variants ≠ [] ∧ ∃ id ∈ S.options.map DesignOption.id,
      (¬ ∃ v ∈ S.variants, v.optionId = id) ∧ p = .missingVariant id) ∨
    (∃ v ∈ S.variants, ∃ prob, p = .variantArchitecture v.optionId prob ∧
      ValidationProblemSpec v.architecture prob) ∨
    (∃ v ∈ S.variants, ∃ gid, p = .variantSatisfactionMismatch v.optionId gid ∧
      VariantMismatchSpec S v gid)

theorem mem_variantProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ variantProblems S ↔ VariantProblemSpec S p := by
  unfold variantProblems variantProblemLists VariantProblemSpec
  rw [List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hmem⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ((mem_duplicateVariantProblems_iff S p).1 hmem)
    · exact Or.inr (Or.inl ((mem_unknownVariantProblems_iff S p).1 hmem))
    · exact Or.inr (Or.inr (Or.inl ((mem_missingVariantProblems_iff S p).1 hmem)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((mem_variantArchitectureProblems_iff S p).1 hmem))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ((mem_variantMismatchProblems_iff S p).1 hmem))))
  · rintro (h | h | h | h | h)
    · refine ⟨duplicateVariantProblems S, ?_, (mem_duplicateVariantProblems_iff S p).2 h⟩
      simp [variantProblemLists]
    · refine ⟨unknownVariantProblems S, ?_, (mem_unknownVariantProblems_iff S p).2 h⟩
      simp [variantProblemLists]
    · refine ⟨missingVariantProblems S, ?_, (mem_missingVariantProblems_iff S p).2 h⟩
      simp [variantProblemLists]
    · refine ⟨variantArchitectureProblems S, ?_, (mem_variantArchitectureProblems_iff S p).2 h⟩
      simp [variantProblemLists]
    · refine ⟨variantMismatchProblems S, ?_, (mem_variantMismatchProblems_iff S p).2 h⟩
      simp [variantProblemLists]

end Architecture

namespace Architecture

def TradeStudyProblemSpec (S : TradeStudy) : TradeStudyProblem → Prop
  | .architecture prob => ValidationProblemSpec S.architecture prob
  | .duplicateOption id =>
      id ∈ S.options.map DesignOption.id ∧
        (S.options.map DesignOption.id).count id > 1
  | .duplicateSatisfiedGoal optionId goal =>
      ∃ o ∈ S.options, o.id = optionId ∧
        goal ∈ o.satisfies ∧ o.satisfies.count goal > 1
  | .unknownSatisfiedGoal optionId goal =>
      ∃ o ∈ S.options, o.id = optionId ∧
        goal ∈ o.satisfies ∧ goal ∉ S.architecture.goals.map Goal.id
  | .chosenNotFound id =>
      S.chosen = some id ∧ id ∉ S.options.map DesignOption.id
  | .duplicateGoalWeight goal =>
      goal ∈ S.goalWeights.map GoalWeight.goal ∧
        (S.goalWeights.map GoalWeight.goal).count goal > 1
  | .unknownWeightedGoal goal =>
      goal ∈ S.goalWeights.map GoalWeight.goal ∧
        goal ∉ S.architecture.goals.map Goal.id
  | .duplicateWeightedOption oid =>
      oid ∈ S.weightedOptions.map WeightedOption.optionId ∧
        (S.weightedOptions.map WeightedOption.optionId).count oid > 1
  | .unknownWeightedOption oid =>
      oid ∈ S.weightedOptions.map WeightedOption.optionId ∧
        oid ∉ S.options.map DesignOption.id
  | .unknownScoreGoal optionId goal =>
      ∃ wo ∈ S.weightedOptions, wo.optionId = optionId ∧
        goal ∈ wo.scores.map PartialScore.goal ∧
          goal ∉ S.architecture.goals.map Goal.id
  | .invalidScoreInterval optionId goal =>
      ∃ wo ∈ S.weightedOptions, wo.optionId = optionId ∧
        ∃ sc ∈ wo.scores, sc.goal = goal ∧ sc.high < sc.low
  | .duplicateVariant id =>
      id ∈ S.variants.map OptionVariant.optionId ∧
        (S.variants.map OptionVariant.optionId).count id > 1
  | .unknownVariant id =>
      ∃ v ∈ S.variants, v.optionId = id ∧
        id ∉ S.options.map DesignOption.id
  | .missingVariant id =>
      S.variants ≠ [] ∧ id ∈ S.options.map DesignOption.id ∧
        ¬ ∃ v ∈ S.variants, v.optionId = id
  | .variantArchitecture oid prob =>
      ∃ v ∈ S.variants, v.optionId = oid ∧
        ValidationProblemSpec v.architecture prob
  | .variantSatisfactionMismatch oid gid =>
      ∃ v ∈ S.variants, v.optionId = oid ∧ VariantMismatchSpec S v gid
  | .invalidConstraint code subject =>
      code = .duplicateScore ∧ ∃ wo ∈ S.weightedOptions,
        subject ∈ wo.scores.map PartialScore.goal ∧
          (wo.scores.map PartialScore.goal).count subject > 1
  | .optionCoverageShortfall _ _ => False

end Architecture

namespace Architecture

set_option maxHeartbeats 3000000 in
theorem mem_tradeStudyProblems_iff (S : TradeStudy) (p : TradeStudyProblem) :
    p ∈ tradeStudyProblems S ↔ TradeStudyProblemSpec S p := by
  cases p <;>
    simp [-List.mem_filterMap, tradeStudyProblems, tradeStudyProblemLists,
      TradeStudyProblemSpec, VariantProblemSpec,
      mem_architectureStudyProblems_iff, mem_duplicateOptionProblems_iff,
      mem_optionGoalProblems_iff, mem_chosenOptionProblems_iff,
      mem_duplicateGoalWeightProblems_iff, mem_unknownGoalWeightProblems_iff,
      mem_duplicateWeightedOptionProblems_iff, mem_unknownWeightedOptionProblems_iff,
      mem_weightedScoreProblems_iff, mem_variantProblems_iff] <;> grind

theorem tradeStudyProblems_eq_nil_iff (S : TradeStudy) :
    tradeStudyProblems S = [] ↔ ∀ p, ¬ TradeStudyProblemSpec S p := by
  constructor
  · intro h p hspec
    have hmem := (mem_tradeStudyProblems_iff S p).2 hspec
    rw [h] at hmem
    simp at hmem
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hmem
    exact h p ((mem_tradeStudyProblems_iff S p).1 hmem)

theorem tradeStudyWellFormed_eq_true_iff_spec (S : TradeStudy) :
    tradeStudyWellFormed S = true ↔ ∀ p, ¬ TradeStudyProblemSpec S p := by
  rw [tradeStudyWellFormed_eq_true_iff, tradeStudyProblems_eq_nil_iff]

end Architecture
