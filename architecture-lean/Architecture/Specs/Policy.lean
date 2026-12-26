import Architecture.Semantics.Policy
import Architecture.Specs.Validation
import Architecture.Specs.Modules
import Architecture.Specs.Contracts
import Architecture.Specs.Deployment
import Architecture.Specs.Security
import Architecture.Specs.Quantitative
import Architecture.Specs.Governance
import Architecture.Specs.Evidence
import Architecture.Specs.Runtime
import Architecture.Specs.InformationFlow
import Architecture.Specs.Protocols
import Architecture.Specs.Attestation

namespace Architecture

theorem connectorPortOwner_eq_iff (A : Architecture) (port : Id) (o : Option Id) :
    connectorPortOwner A port = o ↔ PortOwnerComponentSpec A port o := by
  have hEq : connectorPortOwner A port = portOwnerComponent A port := rfl
  rw [hEq]
  exact portOwnerComponent_eq_iff A port o

def SelfConnectorSpec (A : Architecture) (cid : Id) : Prop :=
  ∃ k ∈ A.connectors, k.id = cid ∧
    ∃ client server,
      PortOwnerComponentSpec A k.client (some client) ∧
        PortOwnerComponentSpec A k.server (some server) ∧ client = server

theorem mem_selfConnectors_iff (A : Architecture) (cid : Id) :
    cid ∈ selfConnectors A ↔ SelfConnectorSpec A cid := by
  unfold selfConnectors SelfConnectorSpec
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hkFilter, rfl⟩
    rw [List.mem_filter] at hkFilter
    rcases hkFilter with ⟨hk, hself⟩
    refine ⟨k, hk, rfl, ?_⟩
    unfold connectorIsSelf at hself
    cases hc : connectorPortOwner A k.client with
    | none => simp [hc] at hself
    | some client =>
        cases hs : connectorPortOwner A k.server with
        | none => simp [hc, hs] at hself
        | some server =>
            have hbeq : client = server := by simpa [hc, hs] using hself
            refine ⟨client, server, ?_, ?_, hbeq⟩
            · exact (connectorPortOwner_eq_iff A k.client (some client)).1 hc
            · exact (connectorPortOwner_eq_iff A k.server (some server)).1 hs
  · rintro ⟨k, hk, rfl, client, server, hclient, hserver, hEq⟩
    refine ⟨k, ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨hk, ?_⟩
    unfold connectorIsSelf
    have hc : connectorPortOwner A k.client = some client :=
      (connectorPortOwner_eq_iff A k.client (some client)).2 hclient
    have hs : connectorPortOwner A k.server = some server :=
      (connectorPortOwner_eq_iff A k.server (some server)).2 hserver
    rw [hc, hs]
    simp [hEq]

theorem mem_coverageCheck_iff (metric : CoverageMetric) (required actual : Nat)
    (v : PolicyViolation) :
    v ∈ coverageCheck metric required actual ↔
      actual < required ∧
        v = .coverageShortfall ⟨metric, required, actual⟩ := by
  unfold coverageCheck
  by_cases h : actual < required
  · rw [ite_eq_left h, List.mem_singleton]
    exact ⟨fun hv => ⟨h, hv⟩, fun hc => hc.2⟩
  · rw [ite_eq_right h]
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨hlt, _⟩
    exact h hlt

theorem mem_if_then_list_else_nil {α : Type} (b : Bool) (x : α) (l : List α) :
    x ∈ (if b then l else []) ↔ b = true ∧ x ∈ l := by
  cases b <;> simp

theorem mem_crossOwnerReadPolicyProblems_iff (A : Architecture)
    (v : PolicyViolation) :
    v ∈ crossOwnerReadPolicyProblems A ↔
      ∃ reader store owner, CrossOwnerRead A reader store owner ∧
        v = .crossOwnerReadIssue reader store owner := by
  unfold crossOwnerReadPolicyProblems
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, hsome⟩
    rcases mem_crossOwnerReads_exists hi with ⟨r, s, o, rfl⟩
    have hdiag : Issue.crossOwnerRead r s o ∈ diagnosticIssues A := by
      unfold diagnosticIssues
      simp only [List.mem_append]
      exact Or.inr (Or.inr (Or.inr (Or.inr hi)))
    have hcross : CrossOwnerRead A r s o :=
      (mem_crossOwnerRead_iff A r s o).1 hdiag
    simp only at hsome
    exact ⟨r, s, o, hcross, (Option.some.inj hsome).symm⟩
  · rintro ⟨reader, store, owner, hcross, rfl⟩
    refine ⟨Issue.crossOwnerRead reader store owner, ?_, ?_⟩
    · rw [mem_crossOwnerReads_iff]
      rcases hcross with ⟨r, hr, hreader, hstore, howner, hne⟩
      refine ⟨r, hr, ?_⟩
      rw [hstore, howner]
      have hbeq : (owner == r.reader) = false := by
        cases hb : (owner == r.reader) with
        | false => rfl
        | true =>
            exfalso
            have : owner = r.reader := beq_iff_eq.1 hb
            rw [hreader] at this
            exact hne this
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      rw [hreader]
    · simp

end Architecture

namespace Architecture

theorem mem_map_eq_iff {α β : Type} {f : α → β} {l : List α} {b : β} :
    b ∈ l.map f ↔ ∃ a ∈ l, b = f a := by
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, h.symm⟩
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, h.symm⟩

def CoverageShortfallAt (v : PolicyViolation) (metric : CoverageMetric)
    (required actual : Nat) : Prop :=
  actual < required ∧ v = .coverageShortfall ⟨metric, required, actual⟩

end Architecture

namespace Architecture

def RawPolicyViolationSpec (P : PolicyProfile) (A : Architecture)
    (v : PolicyViolation) : Prop :=
  (P.requireOwnerPrincipals = true ∧
    ∃ o, OwnerPrincipalViolationSpec A o ∧ v = .ownerNotPrincipal o) ∨
  (P.requireDecisionRecords = true ∧
    ∃ d, MissingDecisionRecordSpec A d ∧ v = .missingDecisionRecord d) ∨
  (P.requireDecisionLinks = true ∧
    ∃ d, MissingDecisionLinkSpec A d ∧ v = .missingDecisionLink d) ∨
  (P.requireNoCrossOwnerReads = true ∧
    ∃ reader store owner, CrossOwnerRead A reader store owner ∧
      v = .crossOwnerReadIssue reader store owner) ∨
  (P.rejectExpiredWaivers = true ∧
    ∃ w, ExpiredWaiverSpec A w ∧ v = .expiredWaiver w) ∨
  (P.rejectRetiredInUse = true ∧
    ∃ c, RetiredComponentInUseSpec A c ∧ v = .retiredComponentInUse c) ∨
  (P.rejectDeprecatedWithoutReplacement = true ∧
    ∃ c, DeprecatedWithoutReplacementSpec A c ∧
      v = .deprecatedWithoutReplacement c) ∨
  (P.rejectIncompleteMigrations = true ∧
    ∃ m, IncompleteMigrationSpec A m ∧ v = .incompleteMigration m) ∨
  (P.requireModulePolicy = true ∧
    ∃ d, (d ∈ A.moduleDependencies ∧ DependencyLayerViolationSpec A d) ∧
      v = .layerViolation d) ∨
  (P.requireModulePolicy = true ∧
    ∃ m, CyclicModuleSpec A m ∧ v = .dependencyCycle m) ∨
  (P.forbidSelfConnectors = true ∧
    ∃ cid, SelfConnectorSpec A cid ∧ v = .selfConnector cid) ∨
  (P.requireConnectorContracts = true ∧
    ∃ cid, (∃ k ∈ A.connectors, k.id = cid ∧
      (¬ HasPortContract A k.client ∨ ¬ HasPortContract A k.server)) ∧
      v = .missingPortContract cid) ∨
  (P.requireConnectorContracts = true ∧
    ∃ cid, (∃ k ∈ A.connectors, k.id = cid ∧
      ∃ client server, FirstPortContract A k.client client ∧
        FirstPortContract A k.server server ∧
          ¬ ContractCompatibleSpec client server) ∧
      v = .incompatiblePortContract cid) ∨
  (P.requireDeploymentDomains = true ∧
    ∃ c, ReplicaDeficitSpec A c ∧ v = .replicaDeficit c) ∨
  (P.requireDeploymentDomains = true ∧
    ∃ r, (r ∈ A.separationRequirements ∧ SeparationViolatedSpec A r) ∧
      v = .separationViolation r) ∨
  (P.requireDeploymentDomains = true ∧
    ∃ u, UnitMissingEnvironmentSpec A u ∧ v = .unitMissingEnvironment u) ∨
  (P.requireDeploymentDomains = true ∧
    ∃ u, UnitMissingFailureDomainSpec A u ∧ v = .unitMissingFailureDomain u) ∨
  (P.requireDeploymentDomains = true ∧
    ∃ e, ProductionEnvironmentIssueSpec A e ∧
      v = .productionEnvironmentWithoutFailureDomain e) ∨
  (P.requireSecurityPolicy = true ∧
    ∃ dv, DataAccessFindingSpec A dv ∧ v = .dataAccessViolation dv) ∨
  (P.requireSecurityPolicy = true ∧
    ∃ cid, UnauthorizedCrossZoneSpec A cid ∧ v = .unauthorizedCrossZone cid) ∨
  (P.requireQuantitativeTargets = true ∧
    ∃ issue, ThresholdIssueSpec A issue ∧ v = .thresholdIssue issue) ∨
  (P.requireQuantitativeTargets = true ∧
    CoverageShortfallAt v .scenarioThresholds A.scenarios.length
      A.scenarioThresholds.length) ∨
  (P.requireDeploymentDomains = true ∧
    CoverageShortfallAt v .replicaPolicies A.components.length
      A.replicaPolicies.length) ∨
  (P.requireSecurityPolicy = true ∧
    CoverageShortfallAt v .componentZones A.components.length
      A.componentZones.length) ∨
  (P.requireSecurityPolicy = true ∧
    CoverageShortfallAt v .componentClearances A.components.length
      A.componentClearances.length) ∨
  (P.requireSecurityPolicy = true ∧
    CoverageShortfallAt v .storeClassifications A.stores.length
      A.dataClassifications.length) ∨
  (P.requireModuleCoverage = true ∧
    CoverageShortfallAt v .modules 1 A.modules.length) ∨
  (P.requireLifecycleCoverage = true ∧
    CoverageShortfallAt v .lifecycle A.components.length A.lifecycle.length) ∨
  (P.requireEvidenceExpiry = true ∧
    ∃ a, (a ∈ A.assessments ∧ a.expiresAt = none) ∧
      v = .evidenceWithoutExpiry a) ∨
  (P.requireEvidenceBinding = true ∧
    ∃ a, (a ∈ A.assessments ∧
      ((a.artifactDigest = none ∨ a.commit = none) ∨ a.issuer = none)) ∧
        v = .unboundEvidence a) ∨
  (P.requireInformationFlow = true ∧
    ∃ w, (∃ sc ∈ A.dataClassifications,
      w.store = sc.store ∧ w.storeClassification = sc.classification ∧
        ClearanceForSpec A w.sinkComponent (some w.sinkClearance) ∧
        w.sinkClearance.rank < sc.classification.rank ∧
        ∃ u ∈ storeReaders A sc.store, ∃ k, k ≤ A.components.length + 1 ∧
          FlowReachesIn A sc.classification.rank k u w.sinkComponent) ∧
      v = .transitiveFlowViolation w) ∨
  (P.requireProtocolSafety = true ∧
    ∃ pv, ProtocolViolationSpec A pv ∧ v = .protocolViolation pv) ∨
  (P.requireCryptographicAttestation = true ∧
    ∃ a, (a ∈ A.assessments ∧ assessmentSignatureValid A a = false) ∧
      v = .unverifiedAttestation a) ∨
  CoverageShortfallAt v .components P.minComponents A.components.length ∨
  CoverageShortfallAt v .goals P.minGoals A.goals.length ∨
  CoverageShortfallAt v .scenarios P.minScenarios A.scenarios.length ∨
  CoverageShortfallAt v .decisions P.minDecisions A.decisions.length

end Architecture

namespace Architecture

set_option maxHeartbeats 4000000 in
theorem mem_rawPolicyViolations_iff (P : PolicyProfile) (A : Architecture)
    (v : PolicyViolation) :
    v ∈ rawPolicyViolations P A ↔ RawPolicyViolationSpec P A v := by
  constructor
  · intro h
    simpa [-List.mem_map, -List.mem_filterMap,
    rawPolicyViolations, rawPolicyViolationLists, RawPolicyViolationSpec,
    CoverageShortfallAt, mem_if_then_list_else_nil, mem_map_eq_iff,
    mem_crossOwnerReadPolicyProblems_iff, mem_ownerPrincipalViolations_iff,
    mem_missingDecisionRecords_iff, mem_missingDecisionLinks_iff,
    mem_expiredWaivers_iff, mem_retiredComponentsInUse_iff,
    mem_deprecatedWithoutReplacement_iff, mem_incompleteMigrations_iff,
    mem_layerViolations_iff, mem_cyclicModules_iff, mem_selfConnectors_iff,
    mem_missingContractConnectors_iff, mem_incompatibleContractConnectors_iff,
    mem_replicaDeficits_iff, mem_separationViolations_iff,
    mem_unitsMissingEnvironment_iff, mem_unitsMissingFailureDomain_iff,
    mem_productionEnvironmentIssues_iff,
    SecurityProof.mem_dataAccessViolations_iff,
    SecurityProof.mem_unauthorizedCrossZoneConnectors_iff,
    QuantitativeProof.mem_quantitativeIssues_iff,
    mem_transitiveFlowViolations_iff, mem_protocolViolations_iff,
    mem_unverifiedAttestationAssessments_iff,
    mem_coverageCheck_iff, Option.isNone_iff_eq_none, Bool.or_eq_true,
    List.mem_filter, List.mem_append, List.mem_flatten] using h
  · intro h
    simpa [-List.mem_map, -List.mem_filterMap,
    rawPolicyViolations, rawPolicyViolationLists, RawPolicyViolationSpec,
    CoverageShortfallAt, mem_if_then_list_else_nil, mem_map_eq_iff,
    mem_crossOwnerReadPolicyProblems_iff, mem_ownerPrincipalViolations_iff,
    mem_missingDecisionRecords_iff, mem_missingDecisionLinks_iff,
    mem_expiredWaivers_iff, mem_retiredComponentsInUse_iff,
    mem_deprecatedWithoutReplacement_iff, mem_incompleteMigrations_iff,
    mem_layerViolations_iff, mem_cyclicModules_iff, mem_selfConnectors_iff,
    mem_missingContractConnectors_iff, mem_incompatibleContractConnectors_iff,
    mem_replicaDeficits_iff, mem_separationViolations_iff,
    mem_unitsMissingEnvironment_iff, mem_unitsMissingFailureDomain_iff,
    mem_productionEnvironmentIssues_iff,
    SecurityProof.mem_dataAccessViolations_iff,
    SecurityProof.mem_unauthorizedCrossZoneConnectors_iff,
    QuantitativeProof.mem_quantitativeIssues_iff,
    mem_transitiveFlowViolations_iff, mem_protocolViolations_iff,
    mem_unverifiedAttestationAssessments_iff,
    mem_coverageCheck_iff, Option.isNone_iff_eq_none, Bool.or_eq_true,
    List.mem_filter, List.mem_append, List.mem_flatten] using h

end Architecture

namespace Architecture

def PolicyViolationSpec (P : PolicyProfile) (A : Architecture)
    (v : PolicyViolation) : Prop :=
  RawPolicyViolationSpec P A v

def WaiverRuleMatchesSpec (w : Waiver) (v : PolicyViolation) : Prop :=
  match w.rule with
  | none => True
  | some r => r = policyViolationRule v

def WaiverAppliesSpec (A : Architecture) (w : Waiver) (v : PolicyViolation) : Prop :=
  A.asOf ≤ w.expiresAt ∧ WaiverRuleMatchesSpec w v ∧
    w.subject ∈ policyViolationSubjects v

theorem waiverApplies_eq_true_iff (A : Architecture) (w : Waiver) (v : PolicyViolation) :
    waiverApplies A w v = true ↔ WaiverAppliesSpec A w v := by
  unfold waiverApplies WaiverAppliesSpec WaiverRuleMatchesSpec
  rw [Bool.and_eq_true, Bool.and_eq_true]
  simp only [decide_eq_true_eq, List.contains_iff_mem]
  cases w.rule with
  | none => simp
  | some r => simp [beq_iff_eq, and_assoc]

def UnwaivedPolicyViolationSpec (P : PolicyProfile) (A : Architecture)
    (v : PolicyViolation) : Prop :=
  RawPolicyViolationSpec P A v ∧
    ¬ ∃ w ∈ A.waivers, WaiverAppliesSpec A w v

def WaivedPolicyViolationSpec (P : PolicyProfile) (A : Architecture)
    (v : PolicyViolation) : Prop :=
  RawPolicyViolationSpec P A v ∧
    ∃ w ∈ A.waivers, WaiverAppliesSpec A w v

theorem mem_policyViolations_iff (P : PolicyProfile) (A : Architecture)
    (v : PolicyViolation) :
    v ∈ policyViolations P A ↔ UnwaivedPolicyViolationSpec P A v := by
  unfold policyViolations UnwaivedPolicyViolationSpec
  rw [List.mem_filter]
  constructor
  · rintro ⟨hraw, hnot⟩
    have hanyFalse : A.waivers.any (fun w => waiverApplies A w v) = false := by
      cases hb : A.waivers.any (fun w => waiverApplies A w v) with
      | false => rfl
      | true =>
          exfalso
          have : (!(true)) = true := by simpa [hb] using hnot
          simp at this
    refine ⟨(mem_rawPolicyViolations_iff P A v).1 hraw, ?_⟩
    rintro ⟨w, hw, hspec⟩
    have htrue : A.waivers.any (fun w => waiverApplies A w v) = true := by
      rw [List.any_eq_true]
      exact ⟨w, hw, (waiverApplies_eq_true_iff A w v).2 hspec⟩
    rw [hanyFalse] at htrue
    simp at htrue
  · rintro ⟨hraw, hnone⟩
    have hanyFalse : A.waivers.any (fun w => waiverApplies A w v) = false := by
      cases hb : A.waivers.any (fun w => waiverApplies A w v) with
      | false => rfl
      | true =>
          exfalso
          rw [List.any_eq_true] at hb
          rcases hb with ⟨w, hw, happ⟩
          exact hnone ⟨w, hw, (waiverApplies_eq_true_iff A w v).1 happ⟩
    refine ⟨(mem_rawPolicyViolations_iff P A v).2 hraw, ?_⟩
    simp [hanyFalse]

theorem mem_waivedPolicyViolations_iff (P : PolicyProfile) (A : Architecture)
    (v : PolicyViolation) :
    v ∈ waivedPolicyViolations P A ↔ WaivedPolicyViolationSpec P A v := by
  unfold waivedPolicyViolations WaivedPolicyViolationSpec
  rw [List.mem_filter]
  constructor
  · rintro ⟨hraw, hany⟩
    rw [List.any_eq_true] at hany
    rcases hany with ⟨w, hw, happ⟩
    exact ⟨(mem_rawPolicyViolations_iff P A v).1 hraw, w, hw,
      (waiverApplies_eq_true_iff A w v).1 happ⟩
  · rintro ⟨hraw, w, hw, hspec⟩
    refine ⟨(mem_rawPolicyViolations_iff P A v).2 hraw, ?_⟩
    rw [List.any_eq_true]
    exact ⟨w, hw, (waiverApplies_eq_true_iff A w v).2 hspec⟩

theorem policyViolations_eq_nil_iff (P : PolicyProfile) (A : Architecture) :
    policyViolations P A = [] ↔
      ∀ v, ¬ UnwaivedPolicyViolationSpec P A v := by
  constructor
  · intro h v hv
    have hmem := (mem_policyViolations_iff P A v).2 hv
    rw [h] at hmem
    simp at hmem
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    exact h v ((mem_policyViolations_iff P A v).1 hv)

def GateAcceptedSpec (P : PolicyProfile) (A : Architecture) : Prop :=
  (∀ p, ¬ ValidationProblemSpec A p) ∧
    (WellFormed A ∧ Aligned A) ∧
      (∀ v, ¬ UnwaivedPolicyViolationSpec P A v)

theorem gateReport_accepted_iff_spec (P : PolicyProfile) (A : Architecture) :
    (gateReport P A).accepted = true ↔ GateAcceptedSpec P A := by
  rw [gateReport_accepted_iff]
  unfold GateAcceptedSpec
  constructor
  · rintro ⟨hvalid, harch, hpv⟩
    refine ⟨(architectureValid_eq_true_iff_spec A).1 hvalid,
      (archOk_eq_true_iff A).1 harch, ?_⟩
    intro v hv
    exact (List.eq_nil_iff_forall_not_mem.1 hpv) v
      ((mem_policyViolations_iff P A v).2 hv)
  · rintro ⟨hvalid, harch, hnone⟩
    refine ⟨(architectureValid_eq_true_iff_spec A).2 hvalid,
      (archOk_eq_true_iff A).2 harch, ?_⟩
    apply List.eq_nil_iff_forall_not_mem.2
    intro v hv
    exact hnone v ((mem_policyViolations_iff P A v).1 hv)

def RuntimeReportCleanSpec (P : PolicyProfile) (now maxAge : Nat)
    (requireProvenance : Bool) (A : Architecture)
    (observations : List RuntimeObservation) : Prop :=
  GateAcceptedSpec P A ∧
    ∀ issue, ¬ RuntimeIssueSpec A now maxAge requireProvenance observations issue

theorem runtimeReconciliationReportWith_clean_eq_true_iff
    (P : PolicyProfile) (now maxAge : Nat) (requireProvenance : Bool)
    (A : Architecture) (observations : List RuntimeObservation) :
    (runtimeReconciliationReportWith P now maxAge requireProvenance A observations).clean = true ↔
      RuntimeReportCleanSpec P now maxAge requireProvenance A observations := by
  unfold runtimeReconciliationReportWith RuntimeReportCleanSpec
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [gateReport_accepted_iff_spec, List.isEmpty_iff, runtimeIssuesFor_eq_nil_iff]

theorem runtimeReconciliationReport_clean_eq_true_iff
    (P : PolicyProfile) (A : Architecture) (observations : List RuntimeObservation) :
    (runtimeReconciliationReport P A observations).clean = true ↔
      RuntimeReportCleanSpec P A.asOf 0 false A observations := by
  unfold runtimeReconciliationReport
  exact runtimeReconciliationReportWith_clean_eq_true_iff P A.asOf 0 false A observations

end Architecture

namespace Architecture

def VariantCoverageProblemSpec (P : PolicyProfile) (S : TradeStudy)
    (p : TradeStudyProblem) : Prop :=
  P.requireOptionVariants = true ∧ S.variants = [] ∧
    ∃ id ∈ S.options.map DesignOption.id, p = .missingVariant id

def OptionCoverageProblemSpec (P : PolicyProfile) (S : TradeStudy)
    (p : TradeStudyProblem) : Prop :=
  S.options.length < P.minTradeOptions ∧
    p = .optionCoverageShortfall P.minTradeOptions S.options.length

theorem mem_variantCoverageProblems_iff (P : PolicyProfile) (S : TradeStudy)
    (p : TradeStudyProblem) :
    p ∈ variantCoverageProblems P S ↔ VariantCoverageProblemSpec P S p := by
  unfold variantCoverageProblems VariantCoverageProblemSpec
  by_cases hreq : P.requireOptionVariants = true
  · simp only [hreq, if_true]
    cases hvar : S.variants with
    | nil =>
        simp [List.mem_map]
        grind
    | cons v vs =>
        simp [hvar]
  · have hfalse : P.requireOptionVariants = false := by
      cases h : P.requireOptionVariants <;> simp_all
    simp [hfalse]

theorem mem_optionCoverageProblems_iff (P : PolicyProfile) (S : TradeStudy)
    (p : TradeStudyProblem) :
    p ∈ optionCoverageProblems P S ↔ OptionCoverageProblemSpec P S p := by
  unfold optionCoverageProblems OptionCoverageProblemSpec
  by_cases hlt : S.options.length < P.minTradeOptions
  · simp [hlt]
  · simp [hlt]

def TradeStudyPolicyProblemSpec (P : PolicyProfile) (S : TradeStudy)
    (p : TradeStudyProblem) : Prop :=
  VariantCoverageProblemSpec P S p ∨ OptionCoverageProblemSpec P S p

theorem mem_tradeStudyPolicyProblems_iff (P : PolicyProfile) (S : TradeStudy)
    (p : TradeStudyProblem) :
    p ∈ tradeStudyPolicyProblems P S ↔ TradeStudyPolicyProblemSpec P S p := by
  unfold tradeStudyPolicyProblems TradeStudyPolicyProblemSpec
  rw [List.mem_append]
  simp only [mem_variantCoverageProblems_iff, mem_optionCoverageProblems_iff]

theorem tradeStudyPolicyProblems_eq_nil_iff (P : PolicyProfile) (S : TradeStudy) :
    tradeStudyPolicyProblems P S = [] ↔
      ∀ p, ¬ TradeStudyPolicyProblemSpec P S p := by
  constructor
  · intro h p hspec
    have hmem := (mem_tradeStudyPolicyProblems_iff P S p).2 hspec
    rw [h] at hmem
    simp at hmem
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hmem
    exact h p ((mem_tradeStudyPolicyProblems_iff P S p).1 hmem)

theorem tradeStudyGateReport_accepted_iff_spec (P : PolicyProfile) (S : TradeStudy) :
    (tradeStudyGateReport P S).accepted = true ↔
      (∀ p, ¬ TradeStudyProblemSpec S p) ∧
        (∀ p, ¬ TradeStudyPolicyProblemSpec P S p) := by
  rw [tradeStudyGateReport_accepted_iff, tradeStudyProblems_eq_nil_iff,
    tradeStudyPolicyProblems_eq_nil_iff]

end Architecture
