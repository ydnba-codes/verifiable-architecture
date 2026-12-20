import Std
import Architecture.Kernel.Axioms

namespace Architecture

/-- A provenance source is declared in `evidenceSources`. -/
def evidenceSourceDeclared (A : Architecture) (source : Id) : Bool :=
  A.evidenceSources.any (fun s => s.id == source)

/-- An assessment is within its validity window for `A.asOf`. -/
def assessmentFresh (A : Architecture) (a : Assessment) : Bool :=
  a.recordedAt <= A.asOf &&
    match a.expiresAt with
    | none => true
    | some expiry => A.asOf <= expiry

/-- Provenance grounding: declared source, matching model version, and fresh. -/
def assessmentProvenanceValid (A : Architecture) (a : Assessment) : Bool :=
  evidenceSourceDeclared A a.source &&
  a.artifactVersion == A.modelVersion &&
  assessmentFresh A a

/-- Assessments that were ignored because their provenance is not grounded. -/
def invalidAssessments (A : Architecture) : List Assessment :=
  A.assessments.filter (fun a => !assessmentProvenanceValid A a)

theorem mem_invalidAssessments_iff {A : Architecture} {a : Assessment} :
    a ∈ invalidAssessments A ↔
      a ∈ A.assessments ∧ assessmentProvenanceValid A a = false := by
  simp [invalidAssessments, List.mem_filter]

/-- All provenance-valid assessments recorded for scenario `sid`. -/
def scenarioAssessments (A : Architecture) (sid : Id) : List Assessment :=
  A.assessments.filter (fun a => a.scenario == sid && assessmentProvenanceValid A a)

def hasPass (A : Architecture) (sid : Id) : Bool :=
  (scenarioAssessments A sid).any (fun a => a.verdict == .pass)

def hasFail (A : Architecture) (sid : Id) : Bool :=
  (scenarioAssessments A sid).any (fun a => a.verdict == .fail)

/-- A scenario has contradictory evidence when both pass and fail are recorded. -/
def evidenceConflict (A : Architecture) (sid : Id) : Bool :=
  hasPass A sid && hasFail A sid

/-- A scenario is satisfied only with positive evidence and no negative evidence. -/
def scenarioSatisfied (A : Architecture) (sid : Id) : Bool :=
  hasPass A sid && !hasFail A sid

/-- A scenario is unverified when neither pass nor fail has been recorded. -/
def scenarioUnverified (A : Architecture) (sid : Id) : Bool :=
  !hasPass A sid && !hasFail A sid

def scenariosForGoal (A : Architecture) (gid : Id) : List Scenario :=
  A.scenarios.filter (fun s => s.goal == gid)

def goalHasFailure (A : Architecture) (gid : Id) : Bool :=
  (scenariosForGoal A gid).any (fun s => hasFail A s.id)

def goalHasAllPass (A : Architecture) (gid : Id) : Bool :=
  let ss := scenariosForGoal A gid
  !ss.isEmpty && ss.all (fun s => scenarioSatisfied A s.id)

inductive GoalStatus where
  | satisfied
  | unverified
  | violated
  deriving DecidableEq, Repr, Inhabited

/-- Three-valued goal status:
`violated` if any scenario fails; otherwise `satisfied` if there is at least
one scenario and all are satisfied; otherwise `unverified`. -/
def goalStatus (A : Architecture) (gid : Id) : GoalStatus :=
  if goalHasFailure A gid then
    .violated
  else if goalHasAllPass A gid then
    .satisfied
  else
    .unverified

def goalSatisfied (A : Architecture) (gid : Id) : Bool :=
  goalStatus A gid == .satisfied

def goalViolated (A : Architecture) (gid : Id) : Bool :=
  goalStatus A gid == .violated

def goalUnverified (A : Architecture) (gid : Id) : Bool :=
  goalStatus A gid == .unverified

/-- A goal is misaligned when it is not satisfied: it is either violated or
still unverified. -/
def goalMisaligned (A : Architecture) (gid : Id) : Bool :=
  !goalSatisfied A gid

/-- Every declared goal is satisfied. Vacuously true when there are no goals. -/
def allGoalsSatisfied (A : Architecture) : Bool :=
  A.goals.all (fun g => goalSatisfied A g.id)

/-- Executable list of goals that are not satisfied (violated or unverified). -/
def misalignedGoals (A : Architecture) : List Id :=
  (A.goals.filter (fun g => goalMisaligned A g.id)).map Goal.id

def violatedGoals (A : Architecture) : List Id :=
  (A.goals.filter (fun g => goalViolated A g.id)).map Goal.id

def unverifiedGoals (A : Architecture) : List Id :=
  (A.goals.filter (fun g => goalUnverified A g.id)).map Goal.id

def ScenarioSatisfied (A : Architecture) (sid : Id) : Prop :=
  scenarioSatisfied A sid = true

def EvidenceConflict (A : Architecture) (sid : Id) : Prop :=
  evidenceConflict A sid = true

def GoalViolated (A : Architecture) (gid : Id) : Prop :=
  goalStatus A gid = .violated

def GoalSatisfied (A : Architecture) (gid : Id) : Prop :=
  goalStatus A gid = .satisfied

def GoalUnverified (A : Architecture) (gid : Id) : Prop :=
  goalStatus A gid = .unverified

def GoalMisaligned (A : Architecture) (gid : Id) : Prop :=
  ¬ GoalSatisfied A gid

def Aligned (A : Architecture) : Prop :=
  ∀ g ∈ A.goals, GoalSatisfied A g.id

def PrebuildReady (A : Architecture) : Prop :=
  WellFormed A ∧ (∀ g ∈ A.goals, ¬ GoalViolated A g.id) ∧
    (∀ s ∈ A.scenarios, ¬ EvidenceConflict A s.id)

theorem scenarioSatisfied_iff (A : Architecture) (sid : Id) :
    ScenarioSatisfied A sid ↔ hasPass A sid = true ∧ hasFail A sid = false := by
  unfold ScenarioSatisfied scenarioSatisfied
  cases hasPass A sid <;> cases hasFail A sid <;> simp

theorem scenarioUnverified_iff (A : Architecture) (sid : Id) :
    scenarioUnverified A sid = true ↔ hasPass A sid = false ∧ hasFail A sid = false := by
  unfold scenarioUnverified
  cases hasPass A sid <;> cases hasFail A sid <;> simp

theorem evidenceConflict_iff (A : Architecture) (sid : Id) :
    EvidenceConflict A sid ↔ hasPass A sid = true ∧ hasFail A sid = true := by
  unfold EvidenceConflict evidenceConflict
  cases hasPass A sid <;> cases hasFail A sid <;> simp

theorem goalStatus_satisfied_iff (A : Architecture) (gid : Id) :
    GoalSatisfied A gid ↔
      goalHasFailure A gid = false ∧ goalHasAllPass A gid = true := by
  unfold GoalSatisfied goalStatus
  cases hf : goalHasFailure A gid <;> cases hp : goalHasAllPass A gid <;> simp

theorem goalStatus_violated_iff (A : Architecture) (gid : Id) :
    GoalViolated A gid ↔ goalHasFailure A gid = true := by
  unfold GoalViolated goalStatus
  cases hf : goalHasFailure A gid <;> cases hp : goalHasAllPass A gid <;> simp

theorem goalStatus_unverified_iff (A : Architecture) (gid : Id) :
    GoalUnverified A gid ↔ goalHasFailure A gid = false ∧ goalHasAllPass A gid = false := by
  unfold GoalUnverified goalStatus
  cases hf : goalHasFailure A gid <;> cases hp : goalHasAllPass A gid <;> simp

theorem goalMisaligned_iff (A : Architecture) (gid : Id) :
    GoalMisaligned A gid ↔ ¬ GoalSatisfied A gid := by
  rfl

theorem goalMisaligned_eq_true_iff (A : Architecture) (gid : Id) :
    goalMisaligned A gid = true ↔ GoalMisaligned A gid := by
  unfold goalMisaligned goalSatisfied GoalMisaligned GoalSatisfied
  cases goalStatus A gid <;> simp

theorem allGoalsSatisfied_iff (A : Architecture) :
    allGoalsSatisfied A = true ↔ Aligned A := by
  unfold allGoalsSatisfied Aligned GoalSatisfied goalSatisfied
  rw [List.all_eq_true]
  constructor
  · intro h g hg
    have := h g hg
    cases hs : goalStatus A g.id <;> simp_all
  · intro h g hg
    have := h g hg
    cases hs : goalStatus A g.id <;> simp_all

theorem mem_misalignedGoals {A : Architecture} {gid : Id} :
    gid ∈ misalignedGoals A ↔
      ∃ g ∈ A.goals, g.id = gid ∧ ¬ GoalSatisfied A g.id := by
  unfold misalignedGoals
  simp only [goalMisaligned_eq_true_iff, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨g, ⟨hg, hnot⟩, rfl⟩
    exact ⟨g, hg, rfl, hnot⟩
  · rintro ⟨g, hg, rfl, hnot⟩
    exact ⟨g, ⟨hg, hnot⟩, rfl⟩

theorem mem_violatedGoals {A : Architecture} {gid : Id} :
    gid ∈ violatedGoals A ↔ ∃ g ∈ A.goals, g.id = gid ∧ GoalViolated A g.id := by
  unfold violatedGoals
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨g, ⟨hg, hv⟩, rfl⟩
    exact ⟨g, hg, rfl, by simpa [goalViolated, GoalViolated] using hv⟩
  · rintro ⟨g, hg, rfl, hv⟩
    exact ⟨g, ⟨hg, by simpa [goalViolated, GoalViolated] using hv⟩, rfl⟩

theorem mem_unverifiedGoals {A : Architecture} {gid : Id} :
    gid ∈ unverifiedGoals A ↔ ∃ g ∈ A.goals, g.id = gid ∧ GoalUnverified A g.id := by
  unfold unverifiedGoals
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨g, ⟨hg, hv⟩, rfl⟩
    exact ⟨g, hg, rfl, by simpa [goalUnverified, GoalUnverified] using hv⟩
  · rintro ⟨g, hg, rfl, hv⟩
    exact ⟨g, ⟨hg, by simpa [goalUnverified, GoalUnverified] using hv⟩, rfl⟩

end Architecture
