import Architecture.Semantics.Deployment
import Architecture.Specs.Common

namespace Architecture

open ListSpec

def EnvironmentOfUnitSpec (A : Architecture) (u : Id) : Option Id → Prop
  | some e =>
      ∃ eu, FirstWhere (fun x : EnvironmentUnit => x.unit = u) A.environmentUnits eu ∧
        eu.environment = e
  | none =>
      FirstMatch (fun x : EnvironmentUnit => x.unit = u) A.environmentUnits none

def NoEnvironmentEntry (A : Architecture) (u : Id) : Prop :=
  FirstMatch (fun x : EnvironmentUnit => x.unit = u) A.environmentUnits none

def FailureDomainOfUnitSpec (A : Architecture) (u : Id) : Option Id → Prop
  | some d =>
      ∃ ud, FirstWhere (fun x : UnitDomain => x.unit = u) A.unitDomains ud ∧
        ud.domain = d
  | none =>
      FirstMatch (fun x : UnitDomain => x.unit = u) A.unitDomains none

def DomainOfComponentSpec (A : Architecture) (c d : Id) : Prop :=
  ∃ p ∈ A.placements, p.component = c ∧
    FailureDomainOfUnitSpec A p.unit (some d)

def DistinctDomainsCount (A : Architecture) (c : Id) (n : Nat) : Prop :=
  ∃ ds : List Id, ds.Nodup ∧
    (∀ d, d ∈ ds ↔ DomainOfComponentSpec A c d) ∧ ds.length = n

def FailureDomainDeclaredSpec (A : Architecture) (d : Id) : Prop :=
  ∃ f ∈ A.failureDomains, f.id = d

def UnitsShareFailureDomainSpec (A : Architecture) (u1 u2 : Id) : Prop :=
  ∃ d, FailureDomainOfUnitSpec A u1 (some d) ∧
    FailureDomainOfUnitSpec A u2 (some d) ∧ FailureDomainDeclaredSpec A d

def PlacementsViolateSeparationSpec (A : Architecture) (kind : SeparationKind)
    (p q : Placement) : Prop :=
  match kind with
  | .differentUnits => p.unit = q.unit
  | .differentDomains =>
      p.unit = q.unit ∨ UnitsShareFailureDomainSpec A p.unit q.unit

def SeparationViolatedSpec (A : Architecture) (r : SeparationRequirement) : Prop :=
  ∃ p ∈ A.placements, p.component = r.first ∧
    ∃ q ∈ A.placements, q.component = r.second ∧
      PlacementsViolateSeparationSpec A r.kind p q

def ReplicaDeficitSpec (A : Architecture) (cid : Id) : Prop :=
  ∃ r ∈ A.replicaPolicies, r.component = cid ∧ r.minReplicas > 0 ∧
    ∃ n, DistinctDomainsCount A r.component n ∧ n < r.minReplicas

def UnitMissingEnvironmentSpec (A : Architecture) (u : Id) : Prop :=
  u ∈ A.deploymentUnits ∧ NoEnvironmentEntry A u

def UnitMissingFailureDomainSpec (A : Architecture) (u : Id) : Prop :=
  u ∈ A.deploymentUnits ∧
    FirstMatch (fun x : UnitDomain => x.unit = u) A.unitDomains none

def ProductionEnvironmentIssueSpec (A : Architecture) (eid : Id) : Prop :=
  ∃ e ∈ A.environments, e.id = eid ∧ e.kind = .production ∧
    ¬ ∃ eu ∈ A.environmentUnits, eu.environment = e.id ∧
      ∃ ud ∈ A.unitDomains, ud.unit = eu.unit

def DeploymentPolicyOkSpec (A : Architecture) : Prop :=
  (∀ c, ¬ ReplicaDeficitSpec A c) ∧
    (∀ r, r ∈ A.separationRequirements → ¬ SeparationViolatedSpec A r)

theorem environmentOfUnit_eq_iff (A : Architecture) (u : Id) (o : Option Id) :
    environmentOfUnit A u = o ↔ EnvironmentOfUnitSpec A u o := by
  unfold environmentOfUnit EnvironmentOfUnitSpec
  cases o with
  | none =>
      rw [Option.map_eq_none_iff, find?_eq_none_iff_firstMatch]
      simp [EnvironmentOfUnitSpec, FirstMatch, beq_iff_eq]
  | some e =>
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨eu, hfind, rfl⟩
        have hfw := (find?_eq_some_iff_firstWhere
          (p := fun x : EnvironmentUnit => x.unit == u) (l := A.environmentUnits) (a := eu)).1 hfind
        exact ⟨eu, by simpa [beq_iff_eq] using hfw, rfl⟩
      · rintro ⟨eu, hfw, rfl⟩
        refine ⟨eu, ?_, rfl⟩
        exact (find?_eq_some_iff_firstWhere
          (p := fun x : EnvironmentUnit => x.unit == u) (l := A.environmentUnits) (a := eu)).2
          (by simpa [beq_iff_eq] using hfw)

theorem failureDomainOfUnit_eq_iff (A : Architecture) (u : Id) (o : Option Id) :
    failureDomainOfUnit A u = o ↔ FailureDomainOfUnitSpec A u o := by
  unfold failureDomainOfUnit FailureDomainOfUnitSpec
  cases o with
  | none =>
      rw [Option.map_eq_none_iff]
      rw [find?_eq_none_iff_firstMatch]
      simp [beq_iff_eq, FirstMatch]
  | some d =>
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨ud, hfind, rfl⟩
        have hfw := (find?_eq_some_iff_firstWhere
          (p := fun x : UnitDomain => x.unit == u) (l := A.unitDomains) (a := ud)).1 hfind
        exact ⟨ud, by simpa [beq_iff_eq] using hfw, rfl⟩
      · rintro ⟨ud, hfw, rfl⟩
        refine ⟨ud, ?_, rfl⟩
        exact (find?_eq_some_iff_firstWhere
          (p := fun x : UnitDomain => x.unit == u) (l := A.unitDomains) (a := ud)).2
          (by simpa [beq_iff_eq] using hfw)

theorem mem_placementsOf_iff (A : Architecture) (c : Id) (p : Placement) :
    p ∈ placementsOf A c ↔ p ∈ A.placements ∧ p.component = c := by
  unfold placementsOf
  rw [List.mem_filter]
  simp [beq_iff_eq]

theorem mem_domainsOfComponent_iff (A : Architecture) (c d : Id) :
    d ∈ distinctDomainsOfComponent A c ↔ DomainOfComponentSpec A c d := by
  unfold distinctDomainsOfComponent DomainOfComponentSpec
  rw [List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hfd⟩
    have hp' := (mem_placementsOf_iff A c p).1 hp
    exact ⟨p, hp'.1, hp'.2, (failureDomainOfUnit_eq_iff A p.unit (some d)).1 hfd⟩
  · rintro ⟨p, hp, hpc, hfd⟩
    refine ⟨p, ?_, (failureDomainOfUnit_eq_iff A p.unit (some d)).2 hfd⟩
    exact (mem_placementsOf_iff A c p).2 ⟨hp, hpc⟩

theorem distinctDomainsCount_exists (A : Architecture) (c : Id) :
    DistinctDomainsCount A c (distinctDomainsOfComponent A c).length := by
  have hnodup : (distinctDomainsOfComponent A c).Nodup := by
    unfold distinctDomainsOfComponent
    exact ListSpec.nodup_eraseDups _
  refine ⟨distinctDomainsOfComponent A c, hnodup, ?_, rfl⟩
  intro d
  exact mem_domainsOfComponent_iff A c d

theorem distinctDomainsCount_eq_length {A : Architecture} {c : Id} {n : Nat}
    (h : DistinctDomainsCount A c n) :
    n = (distinctDomainsOfComponent A c).length := by
  rcases h with ⟨ds, hnodup, hmem, hlen⟩
  have hnodup' : (distinctDomainsOfComponent A c).Nodup := by
    unfold distinctDomainsOfComponent
    exact ListSpec.nodup_eraseDups _
  have hm : ∀ d, d ∈ ds ↔ d ∈ distinctDomainsOfComponent A c := by
    intro d
    rw [hmem d, mem_domainsOfComponent_iff A c d]
  have hlen' := ListSpec.nodup_length_eq_of_mem_iff hnodup hnodup' hm
  omega

theorem mem_replicaDeficits_iff (A : Architecture) (cid : Id) :
    cid ∈ replicaDeficits A ↔ ReplicaDeficitSpec A cid := by
  unfold replicaDeficits ReplicaDeficitSpec
  rw [List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [List.mem_filter] at hr
    have hcond := hr.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    refine ⟨r, hr.1, rfl, hcond.1, ?_⟩
    refine ⟨(distinctDomainsOfComponent A r.component).length,
      distinctDomainsCount_exists A r.component, hcond.2⟩
  · rintro ⟨r, hr, rfl, hpos, n, hcount, hlt⟩
    have heq := distinctDomainsCount_eq_length hcount
    refine ⟨r, ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨hr, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hpos, by omega⟩

theorem failureDomainDeclared_eq_true_iff (A : Architecture) (d : Id) :
    failureDomainDeclared A d = true ↔ FailureDomainDeclaredSpec A d := by
  unfold failureDomainDeclared FailureDomainDeclaredSpec
  simp [List.any_eq_true, beq_iff_eq]

theorem unitsShareFailureDomain_eq_true_iff (A : Architecture) (u1 u2 : Id) :
    unitsShareFailureDomain A u1 u2 = true ↔ UnitsShareFailureDomainSpec A u1 u2 := by
  unfold unitsShareFailureDomain UnitsShareFailureDomainSpec
  cases h1 : failureDomainOfUnit A u1 with
  | none =>
      have hspec1 := (failureDomainOfUnit_eq_iff A u1 none).1 h1
      constructor
      · intro h; simp [h1] at h
      · rintro ⟨d, hd1, hd2, hd3⟩
        have hd1eq := (failureDomainOfUnit_eq_iff A u1 (some d)).2 hd1
        rw [h1] at hd1eq
        simp at hd1eq
  | some d1 =>
      have hspec1 := (failureDomainOfUnit_eq_iff A u1 (some d1)).1 h1
      cases h2 : failureDomainOfUnit A u2 with
      | none =>
          have hspec2 := (failureDomainOfUnit_eq_iff A u2 none).1 h2
          constructor
          · intro h; simp [h1, h2] at h
          · rintro ⟨d, hd1, hd2, hd3⟩
            have hd2eq := (failureDomainOfUnit_eq_iff A u2 (some d)).2 hd2
            rw [h2] at hd2eq
            simp at hd2eq
      | some d2 =>
          have hspec2 := (failureDomainOfUnit_eq_iff A u2 (some d2)).1 h2
          rw [Bool.and_eq_true, beq_iff_eq, failureDomainDeclared_eq_true_iff]
          constructor
          · rintro ⟨h12, hdecl⟩
            subst h12
            exact ⟨d1, hspec1, hspec2, hdecl⟩
          · rintro ⟨d, hd1, hd2, hdecl⟩
            rcases hspec1 with ⟨ud1, hfw1, hdom1⟩
            rcases hd1 with ⟨ud1', hfw1', hdom1'⟩
            rcases hspec2 with ⟨ud2, hfw2, hdom2⟩
            rcases hd2 with ⟨ud2', hfw2', hdom2'⟩
            have hu1 : ud1' = ud1 := firstWhere_unique hfw1' hfw1
            have hu2 : ud2' = ud2 := firstWhere_unique hfw2' hfw2
            have hd1' : d = d1 := by
              rw [hu1] at hdom1'
              exact hdom1'.symm.trans hdom1
            have hd2' : d = d2 := by
              rw [hu2] at hdom2'
              exact hdom2'.symm.trans hdom2
            subst hd1'
            subst hd2'
            exact ⟨rfl, hdecl⟩

theorem placementsViolateSeparation_eq_true_iff (A : Architecture)
    (kind : SeparationKind) (p q : Placement) :
    placementsViolateSeparation A kind p q = true ↔
      PlacementsViolateSeparationSpec A kind p q := by
  cases kind <;>
    simp [placementsViolateSeparation, PlacementsViolateSeparationSpec,
      Bool.or_eq_true, beq_iff_eq, unitsShareFailureDomain_eq_true_iff]

theorem mem_separationViolations_iff (A : Architecture) (r : SeparationRequirement) :
    r ∈ separationViolations A ↔
      r ∈ A.separationRequirements ∧ SeparationViolatedSpec A r := by
  unfold separationViolations SeparationViolatedSpec
  rw [List.mem_filter]
  constructor
  · rintro ⟨hr, hviol⟩
    refine ⟨hr, ?_⟩
    unfold separationViolated at hviol
    simp only [List.any_eq_true] at hviol
    rcases hviol with ⟨p, hp, hany⟩
    have hp' := (mem_placementsOf_iff A r.first p).1 hp
    rcases hany with ⟨q, hq, hpq⟩
    have hq' := (mem_placementsOf_iff A r.second q).1 hq
    exact ⟨p, hp'.1, hp'.2, q, hq'.1, hq'.2,
      (placementsViolateSeparation_eq_true_iff A r.kind p q).1 hpq⟩
  · rintro ⟨hr, p, hp, hpc, q, hq, hqc, hviol⟩
    refine ⟨hr, ?_⟩
    unfold separationViolated
    simp only [List.any_eq_true]
    refine ⟨p, (mem_placementsOf_iff A r.first p).2 ⟨hp, hpc⟩, ?_⟩
    exact ⟨q, (mem_placementsOf_iff A r.second q).2 ⟨hq, hqc⟩,
      (placementsViolateSeparation_eq_true_iff A r.kind p q).2 hviol⟩

theorem mem_unitsMissingEnvironment_iff (A : Architecture) (u : Id) :
    u ∈ unitsMissingEnvironment A ↔ UnitMissingEnvironmentSpec A u := by
  unfold unitsMissingEnvironment UnitMissingEnvironmentSpec NoEnvironmentEntry FirstMatch
  rw [List.mem_filter]
  simp [Bool.not_eq_true', List.any_eq_false, beq_iff_eq, decide_eq_true_eq]

theorem mem_unitsMissingFailureDomain_iff (A : Architecture) (u : Id) :
    u ∈ unitsMissingFailureDomain A ↔ UnitMissingFailureDomainSpec A u := by
  unfold unitsMissingFailureDomain UnitMissingFailureDomainSpec FirstMatch
  rw [List.mem_filter]
  simp [Bool.not_eq_true', List.any_eq_false, beq_iff_eq, decide_eq_true_eq]

theorem mem_productionEnvironmentIssues_iff (A : Architecture) (eid : Id) :
    eid ∈ productionEnvironmentIssues A ↔ ProductionEnvironmentIssueSpec A eid := by
  unfold productionEnvironmentIssues ProductionEnvironmentIssueSpec
  rw [List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [List.mem_filter] at he
    rcases he with ⟨heMem, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨hkind, hnoAny⟩
    refine ⟨e, heMem, rfl, hkind, ?_⟩
    intro hex
    rcases hex with ⟨eu, heu, heq, inner⟩
    rcases inner with ⟨ud, hud, hudEq⟩
    have hany : (A.environmentUnits.any (fun eu =>
        eu.environment == e.id && A.unitDomains.any (fun ud => ud.unit == eu.unit))) = true := by
      rw [List.any_eq_true]
      refine ⟨eu, heu, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · exact heq
      · rw [List.any_eq_true]
        exact ⟨ud, hud, by simpa [beq_iff_eq] using hudEq⟩
    rw [hany] at hnoAny
    simp at hnoAny
  · rintro ⟨e, he, rfl, hkind, hno⟩
    refine ⟨e, ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨he, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, hkind, true_and]
    cases h : (A.environmentUnits.any (fun eu =>
        eu.environment == e.id && A.unitDomains.any (fun ud => ud.unit == eu.unit))) with
    | false => simp
    | true =>
        exfalso
        rw [List.any_eq_true] at h
        rcases h with ⟨eu, heu, hcond⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨heq, hdom⟩
        rw [List.any_eq_true] at hdom
        rcases hdom with ⟨ud, hud, hudEq⟩
        have hudEq' : ud.unit = eu.unit := by simpa [beq_iff_eq] using hudEq
        exact hno ⟨eu, heu, heq, ⟨ud, hud, hudEq'⟩⟩

theorem deploymentPolicyOk_eq_true_iff (A : Architecture) :
    deploymentPolicyOk A = true ↔ DeploymentPolicyOkSpec A := by
  unfold deploymentPolicyOk DeploymentPolicyOkSpec
  simp only [Bool.and_eq_true, beq_iff_eq]
  rw [List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro ⟨hr, hs⟩
    constructor
    · intro c hc; exact hr c ((mem_replicaDeficits_iff A c).2 hc)
    · intro r hreq hviol
      exact hs r ((mem_separationViolations_iff A r).2 ⟨hreq, hviol⟩)
  · rintro ⟨hr, hs⟩
    constructor
    · intro c hc; exact hr c ((mem_replicaDeficits_iff A c).1 hc)
    · intro r hr'
      rcases (mem_separationViolations_iff A r).1 hr' with ⟨hreq, hviol⟩
      exact hs r hreq hviol

end Architecture
