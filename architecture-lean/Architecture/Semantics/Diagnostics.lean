import Std
import Lean.Data.Json
import Architecture.Kernel.Axioms
import Architecture.Semantics.Evidence

namespace Architecture

open Lean

inductive Issue where
  | axiomViolation (ax : KernelAxiom)
  | evidenceConflict (scenario : Id)
  | goalViolated (goal : Id)
  | goalUnverified (goal : Id)
  | crossOwnerRead (reader : Id) (store : Id) (owner : Id)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Reads performed by a component other than the store's recorded owner. -/
def crossOwnerReads (A : Architecture) : List Issue :=
  A.reads.filterMap (fun r =>
    match findOwner A.storeOwners r.store with
    | some o => if o == r.reader then none else some (.crossOwnerRead r.reader r.store o)
    | none => none)

def evidenceConflicts (A : Architecture) : List Id :=
  (A.scenarios.filter (fun s => evidenceConflict A s.id)).map Scenario.id

/-- Unified executable audit. Order: kernel, evidence, goals, data-coupling warnings. -/
def diagnosticIssues (A : Architecture) : List Issue :=
  (kernelViolations A).map Issue.axiomViolation ++
  ((evidenceConflicts A).map Issue.evidenceConflict ++
    ((violatedGoals A).map Issue.goalViolated ++
      ((unverifiedGoals A).map Issue.goalUnverified ++
        crossOwnerReads A)))

/-- Executable verdict for kernel well-formedness and full goal alignment.
Cross-owner-read warnings are advisory and not part of this Boolean. -/
def archOk (A : Architecture) : Bool :=
  kernelOk A && allGoalsSatisfied A

def ScenarioDeclared (A : Architecture) (sid : Id) : Prop :=
  ∃ s ∈ A.scenarios, s.id = sid

def CrossOwnerRead (A : Architecture) (reader store owner : Id) : Prop :=
  ∃ r ∈ A.reads,
    r.reader = reader ∧ r.store = store ∧
    findOwner A.storeOwners store = some owner ∧ owner ≠ reader

/-- Declarative meaning of an issue. -/
def IssueHolds (A : Architecture) : Issue → Prop
  | .axiomViolation ax => ax ∈ kernelAxioms ∧ ¬ Holds ax A
  | .evidenceConflict sid => ScenarioDeclared A sid ∧ EvidenceConflict A sid
  | .goalViolated gid => ∃ g ∈ A.goals, g.id = gid ∧ GoalViolated A g.id
  | .goalUnverified gid => ∃ g ∈ A.goals, g.id = gid ∧ GoalUnverified A g.id
  | .crossOwnerRead reader store owner => CrossOwnerRead A reader store owner

theorem mem_crossOwnerReads_iff (A : Architecture) (i : Issue) :
    i ∈ crossOwnerReads A ↔
      ∃ r ∈ A.reads,
        (match findOwner A.storeOwners r.store with
         | some o =>
           if o == r.reader then false
           else i = .crossOwnerRead r.reader r.store o
         | none => false) := by
  unfold crossOwnerReads
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hmap⟩
    refine ⟨r, hr, ?_⟩
    cases ho : findOwner A.storeOwners r.store with
    | none => simp [ho] at hmap
    | some o =>
      cases hbeq : (o == r.reader) with
      | true => simp [ho, hbeq] at hmap
      | false =>
        simp only [ho, hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hmap ⊢
        exact decide_eq_true_eq.mpr hmap.symm
  · rintro ⟨r, hr, hcond⟩
    refine ⟨r, hr, ?_⟩
    cases ho : findOwner A.storeOwners r.store with
    | none => simp [ho] at hcond
    | some o =>
      cases hbeq : (o == r.reader) with
      | true => simp [ho, hbeq] at hcond
      | false =>
        simp only [ho, hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hcond ⊢
        exact (decide_eq_true_eq.mp hcond).symm

theorem mem_crossOwnerReads_exists {A : Architecture} {i : Issue}
    (h : i ∈ crossOwnerReads A) :
    ∃ r s o : Id, i = .crossOwnerRead r s o := by
  unfold crossOwnerReads at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨ra, _, hmap⟩
  cases ho : findOwner A.storeOwners ra.store with
  | none => simp [ho] at hmap
  | some o =>
    cases hbeq : (o == ra.reader) with
    | true => simp [ho, hbeq] at hmap
    | false =>
      simp only [ho, hbeq, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hmap
      exact ⟨ra.reader, ra.store, o, hmap.symm⟩

theorem mem_evidenceConflicts_iff (A : Architecture) (sid : Id) :
    sid ∈ evidenceConflicts A ↔
      ∃ s ∈ A.scenarios, s.id = sid ∧ EvidenceConflict A s.id := by
  unfold evidenceConflicts
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨s, ⟨hs, hc⟩, rfl⟩
    exact ⟨s, hs, rfl, hc⟩
  · rintro ⟨s, hs, rfl, hc⟩
    exact ⟨s, ⟨hs, hc⟩, rfl⟩

theorem mem_axiomViolation_issue_iff (A : Architecture) (ax : KernelAxiom) :
    Issue.axiomViolation ax ∈ diagnosticIssues A ↔ ax ∈ kernelViolations A := by
  unfold diagnosticIssues
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro (h1 | h2 | h3 | h4 | h5)
    · rcases h1 with ⟨a, ha, hEq⟩; cases hEq; exact ha
    · rcases h2 with ⟨_, _, hEq⟩; cases hEq
    · rcases h3 with ⟨_, _, hEq⟩; cases hEq
    · rcases h4 with ⟨_, _, hEq⟩; cases hEq
    · rcases mem_crossOwnerReads_exists h5 with ⟨_, _, _, hEq⟩; cases hEq
  · intro h
    exact Or.inl ⟨ax, h, rfl⟩

theorem mem_evidenceConflict_issue_iff (A : Architecture) (sid : Id) :
    Issue.evidenceConflict sid ∈ diagnosticIssues A ↔
      ScenarioDeclared A sid ∧ EvidenceConflict A sid := by
  unfold diagnosticIssues
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro (h1 | h2 | h3 | h4 | h5)
    · rcases h1 with ⟨_, _, hEq⟩; cases hEq
    · rcases h2 with ⟨a, ha, hEq⟩
      simp only [evidenceConflicts, List.mem_map, List.mem_filter] at ha
      rcases ha with ⟨s0, hs0, hid⟩
      cases hEq
      subst hid
      exact ⟨⟨s0, hs0.1, rfl⟩, hs0.2⟩
    · rcases h3 with ⟨_, _, hEq⟩; cases hEq
    · rcases h4 with ⟨_, _, hEq⟩; cases hEq
    · rcases mem_crossOwnerReads_exists h5 with ⟨_, _, _, hEq⟩; cases hEq
  · rintro ⟨⟨s, hs, rfl⟩, hconf⟩
    have hconf' : evidenceConflict A s.id = true := hconf
    exact Or.inr (Or.inl ⟨s.id, List.mem_map.2 ⟨s, List.mem_filter.2 ⟨hs, hconf'⟩, rfl⟩, rfl⟩)

theorem mem_goalViolated_issue_iff (A : Architecture) (gid : Id) :
    Issue.goalViolated gid ∈ diagnosticIssues A ↔
      ∃ g ∈ A.goals, g.id = gid ∧ GoalViolated A g.id := by
  unfold diagnosticIssues
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro (h1 | h2 | h3 | h4 | h5)
    · rcases h1 with ⟨_, _, hEq⟩; cases hEq
    · rcases h2 with ⟨_, _, hEq⟩; cases hEq
    · rcases h3 with ⟨a, ha, hEq⟩
      cases hEq
      exact mem_violatedGoals.1 ha
    · rcases h4 with ⟨_, _, hEq⟩; cases hEq
    · rcases mem_crossOwnerReads_exists h5 with ⟨_, _, _, hEq⟩; cases hEq
  · intro h
    exact Or.inr (Or.inr (Or.inl ⟨gid, mem_violatedGoals.2 h, rfl⟩))

theorem mem_goalUnverified_issue_iff (A : Architecture) (gid : Id) :
    Issue.goalUnverified gid ∈ diagnosticIssues A ↔
      ∃ g ∈ A.goals, g.id = gid ∧ GoalUnverified A g.id := by
  unfold diagnosticIssues
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro (h1 | h2 | h3 | h4 | h5)
    · rcases h1 with ⟨_, _, hEq⟩; cases hEq
    · rcases h2 with ⟨_, _, hEq⟩; cases hEq
    · rcases h3 with ⟨_, _, hEq⟩; cases hEq
    · rcases h4 with ⟨a, ha, hEq⟩
      cases hEq
      exact mem_unverifiedGoals.1 ha
    · rcases mem_crossOwnerReads_exists h5 with ⟨_, _, _, hEq⟩; cases hEq
  · intro h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨gid, mem_unverifiedGoals.2 h, rfl⟩)))

theorem mem_crossOwnerRead_iff (A : Architecture) (reader store owner : Id) :
    Issue.crossOwnerRead reader store owner ∈ diagnosticIssues A ↔
      CrossOwnerRead A reader store owner := by
  unfold diagnosticIssues
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro (h1 | h2 | h3 | h4 | h5)
    · rcases h1 with ⟨_, _, hEq⟩; cases hEq
    · rcases h2 with ⟨_, _, hEq⟩; cases hEq
    · rcases h3 with ⟨_, _, hEq⟩; cases hEq
    · rcases h4 with ⟨_, _, hEq⟩; cases hEq
    · rw [mem_crossOwnerReads_iff] at h5
      rcases h5 with ⟨r, hr, hcond⟩
      cases ho : findOwner A.storeOwners r.store with
      | none => simp [ho] at hcond
      | some o =>
        cases hbeq : (o == r.reader) with
        | true => simp [ho, hbeq] at hcond
        | false =>
          have hdec : decide (Issue.crossOwnerRead reader store owner =
              Issue.crossOwnerRead r.reader r.store o) = true := by
            simpa [ho, hbeq] using hcond
          have hid := decide_eq_true_eq.mp hdec
          injection hid with hreader hstore howner
          refine ⟨r, hr, hreader.symm, hstore.symm, ?_, ?_⟩
          · rw [hstore, ho, howner]
          · intro hEq
            rw [howner, hreader] at hEq
            have htrue : (o == r.reader) = true := beq_iff_eq.2 hEq
            rw [htrue] at hbeq
            simp at hbeq
  · rintro ⟨r, hr, rfl, rfl, howner, hne⟩
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    rw [mem_crossOwnerReads_iff]
    refine ⟨r, hr, ?_⟩
    simp only [howner]
    have hbeq : (owner == r.reader) = false := by
      cases h : (owner == r.reader) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.1 h) hne
    simp [hbeq]

/-- **Soundness.** Every issue returned by `diagnosticIssues` satisfies its
declarative specification. -/
theorem diagnosticIssues_sound {A : Architecture} {i : Issue}
    (h : i ∈ diagnosticIssues A) : IssueHolds A i := by
  cases i with
  | axiomViolation ax => exact mem_kernelViolations.1 ((mem_axiomViolation_issue_iff A ax).1 h)
  | evidenceConflict sid => exact (mem_evidenceConflict_issue_iff A sid).1 h
  | goalViolated gid => exact (mem_goalViolated_issue_iff A gid).1 h
  | goalUnverified gid => exact (mem_goalUnverified_issue_iff A gid).1 h
  | crossOwnerRead reader store owner => exact (mem_crossOwnerRead_iff A reader store owner).1 h

/-- **Completeness for kernel violations.** Every violated kernel axiom is reported. -/
theorem kernelViolation_reported {A : Architecture} {ax : KernelAxiom}
    (hax : ax ∈ kernelAxioms) (hviol : ¬ Holds ax A) :
    Issue.axiomViolation ax ∈ diagnosticIssues A :=
  (mem_axiomViolation_issue_iff A ax).2 (mem_kernelViolations.2 ⟨hax, hviol⟩)

/-- **Completeness for evidence conflicts.** Every declared scenario with both
pass and fail evidence is reported. -/
theorem evidenceConflict_reported {A : Architecture} {sid : Id}
    (hdecl : ScenarioDeclared A sid) (hconf : EvidenceConflict A sid) :
    Issue.evidenceConflict sid ∈ diagnosticIssues A :=
  (mem_evidenceConflict_issue_iff A sid).2 ⟨hdecl, hconf⟩

/-- **Completeness for misaligned goals.** Every violated or unverified goal is reported. -/
theorem misalignedGoal_reported {A : Architecture} {g : Goal}
    (hg : g ∈ A.goals) (hmis : ¬ GoalSatisfied A g.id) :
    Issue.goalViolated g.id ∈ diagnosticIssues A ∨
      Issue.goalUnverified g.id ∈ diagnosticIssues A := by
  cases hs : goalStatus A g.id with
  | satisfied => exact absurd hs hmis
  | violated =>
    exact Or.inl ((mem_goalViolated_issue_iff A g.id).2 ⟨g, hg, rfl, hs⟩)
  | unverified =>
    exact Or.inr ((mem_goalUnverified_issue_iff A g.id).2 ⟨g, hg, rfl, hs⟩)

/-- Executable verdict reflects kernel well-formedness and full goal alignment. -/
theorem archOk_eq_true_iff (A : Architecture) :
    archOk A = true ↔ WellFormed A ∧ Aligned A := by
  unfold archOk
  rw [Bool.and_eq_true, kernelOk_eq_true_iff, allGoalsSatisfied_iff]

/-- A clean audit implies kernel well-formedness and goal alignment. -/
theorem clean_implies_wellFormed_and_aligned {A : Architecture}
    (h : diagnosticIssues A = []) : WellFormed A ∧ Aligned A := by
  have hk : kernelViolations A = [] := by
    apply List.eq_nil_iff_forall_not_mem.2
    intro ax hmem
    have hissue : Issue.axiomViolation ax ∈ diagnosticIssues A :=
      (mem_axiomViolation_issue_iff A ax).2 hmem
    rw [h] at hissue
    simp at hissue
  have hwf : WellFormed A := (kernelViolations_eq_nil_iff A).1 hk
  have hnoViol : ∀ g ∈ A.goals, ¬ GoalViolated A g.id := by
    intro g hg hv
    have hissue : Issue.goalViolated g.id ∈ diagnosticIssues A :=
      (mem_goalViolated_issue_iff A g.id).2 ⟨g, hg, rfl, hv⟩
    rw [h] at hissue
    simp at hissue
  have hnoUnv : ∀ g ∈ A.goals, ¬ GoalUnverified A g.id := by
    intro g hg hu
    have hissue : Issue.goalUnverified g.id ∈ diagnosticIssues A :=
      (mem_goalUnverified_issue_iff A g.id).2 ⟨g, hg, rfl, hu⟩
    rw [h] at hissue
    simp at hissue
  refine ⟨hwf, ?_⟩
  intro g hg
  cases hs : goalStatus A g.id with
  | satisfied => exact hs
  | violated => exact absurd hs (hnoViol g hg)
  | unverified => exact absurd hs (hnoUnv g hg)

/-- Conversely, a well-formed and aligned architecture has passing kernel and
goal checks (it may still carry advisory cross-owner-read warnings). -/
theorem wellFormed_and_aligned_implies_archOk {A : Architecture}
    (hwf : WellFormed A) (hal : Aligned A) : archOk A = true :=
  (archOk_eq_true_iff A).2 ⟨hwf, hal⟩

/-- Compact sufficient conditions for pre-build readiness. -/
theorem prebuildReady_of_compact {A : Architecture}
    (hk : kernelOk A = true) (hv : violatedGoals A = []) (he : evidenceConflicts A = []) :
    PrebuildReady A := by
  refine ⟨(kernelOk_eq_true_iff A).1 hk, ?_, ?_⟩
  · intro g hg hviol
    have hmem : g.id ∈ violatedGoals A := mem_violatedGoals.2 ⟨g, hg, rfl, hviol⟩
    rw [hv] at hmem
    simp at hmem
  · intro s hs hconf
    have hmem : s.id ∈ evidenceConflicts A :=
      (mem_evidenceConflicts_iff A s.id).2 ⟨s, hs, rfl, hconf⟩
    rw [he] at hmem
    simp at hmem

end Architecture
