import Architecture.Semantics.Quantitative
import Architecture.Specs.Evidence

namespace Architecture

def ThresholdMetSpec (t : ScenarioThreshold) (value : Nat) : Prop :=
  match t.op with
  | .atLeast => t.target ≤ value
  | .atMost => value ≤ t.target
  | .equal => value = t.target

def PassingAssessmentSpec (A : Architecture) (sid : Id) (a : Assessment) : Prop :=
  a ∈ A.assessments ∧ a.scenario = sid ∧ a.verdict = .pass ∧
    AssessmentProvenanceSpec A a

def ThresholdIssueForSpec (A : Architecture) (t : ScenarioThreshold) :
    ThresholdIssue → Prop
  | .missingObservation s =>
      t.scenario = s ∧ ¬ ∃ a, PassingAssessmentSpec A t.scenario a
  | .missingMeasuredValue s =>
      t.scenario = s ∧ ∃ a,
        PassingAssessmentSpec A t.scenario a ∧ a.observed = none
  | .missingMeasuredUnit s u =>
      t.scenario = s ∧ t.unit = u ∧ ∃ a v,
        PassingAssessmentSpec A t.scenario a ∧ a.observed = some v ∧
          a.observedUnit = none
  | .unitMismatch s expected actual =>
      t.scenario = s ∧ t.unit = expected ∧ ∃ a v,
        PassingAssessmentSpec A t.scenario a ∧ a.observed = some v ∧
          a.observedUnit = some actual ∧ actual ≠ expected
  | .thresholdViolation s observed =>
      t.scenario = s ∧ ∃ a,
        PassingAssessmentSpec A t.scenario a ∧ a.observed = some observed ∧
          a.observedUnit = some t.unit ∧ thresholdMet t observed = false

def ThresholdIssueSpec (A : Architecture) (issue : ThresholdIssue) : Prop :=
  ∃ t ∈ A.scenarioThresholds, ThresholdIssueForSpec A t issue

def QuantitativeOkSpec (A : Architecture) : Prop :=
  ∀ t ∈ A.scenarioThresholds, ∀ issue, ¬ ThresholdIssueForSpec A t issue

theorem thresholdMet_eq_true_iff (t : ScenarioThreshold) (value : Nat) :
    thresholdMet t value = true ↔ ThresholdMetSpec t value := by
  cases t with
  | mk scenario unit op target =>
      cases op <;> simp [thresholdMet, ThresholdMetSpec]

theorem mem_passingAssessments_iff (A : Architecture) (sid : Id) (a : Assessment) :
    a ∈ (scenarioAssessments A sid).filter (fun a => a.verdict == .pass) ↔
      PassingAssessmentSpec A sid a := by
  simp [PassingAssessmentSpec, scenarioAssessments, List.mem_filter,
    Bool.and_eq_true, beq_iff_eq, assessmentProvenanceValid_eq_true_iff]
  intro _
  constructor
  · rintro ⟨hv, hs, hp⟩; exact ⟨hs, hv, hp⟩
  · rintro ⟨hs, hv, hp⟩; exact ⟨hv, hs, hp⟩

end Architecture

namespace Architecture.QuantitativeProof

open Architecture

theorem mem_passes_iff (A : Architecture) (sid : Id) (a : Assessment) :
    a ∈ (scenarioAssessments A sid).filter (fun a => a.verdict == .pass) ↔
      PassingAssessmentSpec A sid a :=
  mem_passingAssessments_iff A sid a

theorem passes_empty_iff_no_spec (A : Architecture) (sid : Id) :
    ((scenarioAssessments A sid).filter (fun a => a.verdict == .pass)).isEmpty = true ↔
      ¬ ∃ a, PassingAssessmentSpec A sid a := by
  constructor
  · intro h ⟨a, ha⟩
    have hmem : a ∈ (scenarioAssessments A sid).filter (fun a => a.verdict == .pass) :=
      (mem_passes_iff A sid a).2 ha
    have hnil : (scenarioAssessments A sid).filter (fun a => a.verdict == .pass) = [] :=
      List.isEmpty_iff.1 h
    rw [hnil] at hmem
    simp at hmem
  · intro h
    rw [List.isEmpty_iff]
    rw [List.eq_nil_iff_forall_not_mem]
    intro a ha
    exact h ⟨a, (mem_passes_iff A sid a).1 ha⟩

theorem mem_quantitativeIssues_iff (A : Architecture) (issue : ThresholdIssue) :
    issue ∈ quantitativeIssues A ↔ ThresholdIssueSpec A issue := by
  unfold quantitativeIssues ThresholdIssueSpec
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, hmem⟩
    refine ⟨t, ht, ?_⟩
    by_cases h : ((scenarioAssessments A t.scenario).filter (fun a => a.verdict == .pass)).isEmpty
    · have hnone := (passes_empty_iff_no_spec A t.scenario).1 h
      simp [h] at hmem
      subst hmem
      exact ⟨rfl, hnone⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨a, ha, hia⟩
      have haspec := (mem_passes_iff A t.scenario a).1 ha
      cases ho : a.observed with
      | none =>
          simp [ho] at hia
          subst hia
          exact ⟨rfl, a, haspec, ho⟩
      | some v =>
          cases hu : a.observedUnit with
          | none =>
              simp [ho, hu] at hia
              subst hia
              exact ⟨rfl, rfl, a, v, haspec, ho, hu⟩
          | some u =>
              by_cases huv : u = t.unit
              · subst huv
                simp [ho, hu] at hia
                by_cases hmet : thresholdMet t v = true
                · simp [hmet] at hia
                · have hmet' : thresholdMet t v = false := by cases hv : thresholdMet t v <;> simp_all
                  simp [hmet'] at hia
                  subst hia
                  exact ⟨rfl, a, haspec, ho, hu, hmet'⟩
              · have hneq : (u != t.unit) = true := by simp [huv]
                simp [ho, hu, hneq] at hia
                subst hia
                exact ⟨rfl, rfl, a, v, haspec, ho, hu, huv⟩
  · rintro ⟨t, ht, hspec⟩
    refine ⟨t, ht, ?_⟩
    by_cases h : ((scenarioAssessments A t.scenario).filter (fun a => a.verdict == .pass)).isEmpty
    · have hnone := (passes_empty_iff_no_spec A t.scenario).1 h
      cases issue <;> simp [ThresholdIssueForSpec] at hspec
      · rcases hspec with ⟨rfl, _⟩
        simp [h]
      all_goals (exfalso; grind)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [List.mem_flatMap]
      cases issue with
      | missingObservation s =>
          rcases hspec with ⟨rfl, hnone⟩
          exfalso
          have hne : (scenarioAssessments A t.scenario).filter (fun a => a.verdict == .pass) ≠ [] := by
            intro he
            exact h (by simp [he])
          rcases List.exists_mem_of_ne_nil _ hne with ⟨a, ha⟩
          exact hnone ⟨a, (mem_passes_iff A t.scenario a).1 ha⟩
      | missingMeasuredValue s =>
          rcases hspec with ⟨rfl, a, hrest⟩
          rcases hrest with ⟨ha, ho⟩
          refine ⟨a, (mem_passes_iff A t.scenario a).2 ha, ?_⟩
          simp [ho]
      | missingMeasuredUnit s u =>
          rcases hspec with ⟨rfl, rfl, a, v, hrest⟩
          rcases hrest with ⟨ha, ho, hu⟩
          refine ⟨a, (mem_passes_iff A t.scenario a).2 ha, ?_⟩
          simp [ho, hu]
      | unitMismatch s expected actual =>
          rcases hspec with ⟨rfl, rfl, a, v, hrest⟩
          rcases hrest with ⟨ha, ho, hu, hneq⟩
          have hneqb : (actual != t.unit) = true := by simp [hneq]
          refine ⟨a, (mem_passes_iff A t.scenario a).2 ha, ?_⟩
          simp [ho, hu, hneqb]
      | thresholdViolation s observed =>
          rcases hspec with ⟨rfl, a, hrest⟩
          rcases hrest with ⟨ha, ho, hu, hmet⟩
          refine ⟨a, (mem_passes_iff A t.scenario a).2 ha, ?_⟩
          simp [ho, hu, hmet]

theorem quantitativeOk_eq_true_iff (A : Architecture) :
    quantitativeOk A = true ↔ QuantitativeOkSpec A := by
  unfold quantitativeOk QuantitativeOkSpec
  simp only [decide_eq_true_eq]
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h t ht issue hi
    exact h issue ((mem_quantitativeIssues_iff A issue).2 ⟨t, ht, hi⟩)
  · intro h issue hmem
    rcases (mem_quantitativeIssues_iff A issue).1 hmem with ⟨t, ht, hi⟩
    exact h t ht issue hi

end Architecture.QuantitativeProof
