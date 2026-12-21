import Std
import Architecture.Kernel.Witness
import Architecture.Kernel.Independence
import Architecture.Semantics.Diagnostics

namespace Architecture.Examples

open Architecture

/-- Direct shared-database access: the web component reads and writes the
orders store even though `orders` owns it. -/
def sharedDatabaseArchitecture : Architecture :=
  { baseArchitecture with
    reads := baseArchitecture.reads ++ [⟨"web", "orders.db"⟩]
    writes := baseArchitecture.writes ++ [⟨"web", "orders.db"⟩] }

theorem sharedDatabase_reports_sovereignty :
    Issue.axiomViolation .dataSovereignty ∈ diagnosticIssues sharedDatabaseArchitecture := by
  decide

theorem sharedDatabase_reports_crossOwnerRead :
    Issue.crossOwnerRead "web" "orders.db" "orders" ∈
      diagnosticIssues sharedDatabaseArchitecture := by
  decide

theorem sharedDatabase_not_ok : archOk sharedDatabaseArchitecture = false := by
  decide

/-- Contradictory evidence: the same scenario has both a pass and a fail. -/
def contradictoryEvidenceArchitecture : Architecture :=
  { baseArchitecture with
    assessments :=
      [ ⟨"checkout-latency", .pass, "ci-checkout", 1, 50, some 200, some 120, some "ms", some "sha256:artifact", some "commit-main", some "ci-checkout", some "sig-main"⟩
      , ⟨"checkout-latency", .fail, "ci-checkout", 1, 60, some 200, some 90, some "ms", some "sha256:artifact", some "commit-main", some "ci-checkout", some "sig-main"⟩ ] }

theorem contradictory_reports_conflict :
    Issue.evidenceConflict "checkout-latency" ∈
      diagnosticIssues contradictoryEvidenceArchitecture := by
  decide

theorem contradictory_reports_violated_goal :
    Issue.goalViolated "checkout-correctness" ∈
      diagnosticIssues contradictoryEvidenceArchitecture := by
  decide

/-- Goal misalignment: the only scenario has failed evidence. -/
def misalignedArchitecture : Architecture :=
  { baseArchitecture with
    assessments :=
      [ ⟨"checkout-latency", .fail, "ci-checkout", 1, 60, some 200, some 90, some "ms", some "sha256:artifact", some "commit-main", some "ci-checkout", some "sig-main"⟩ ] }

theorem misaligned_reports_violated_goal :
    Issue.goalViolated "checkout-correctness" ∈ diagnosticIssues misalignedArchitecture := by
  decide

theorem misaligned_not_aligned : ¬ Aligned misalignedArchitecture := by
  intro h
  have hok : archOk misalignedArchitecture = true :=
    (archOk_eq_true_iff _).2 ⟨(kernelOk_eq_true_iff _).1 (by decide), h⟩
  have hfalse : archOk misalignedArchitecture = false := by decide
  rw [hfalse] at hok
  simp at hok

/-- Pre-build gap: the architecture is well-formed, but the goal has no
assessment yet, so it is reported as unverified rather than silently accepted. -/
def prebuildArchitecture : Architecture :=
  { baseArchitecture with assessments := [] }

theorem prebuild_diagnosticIssues :
    diagnosticIssues prebuildArchitecture = [.goalUnverified "checkout-correctness"] := by
  decide

theorem prebuild_kernelOk : kernelOk prebuildArchitecture = true := by
  decide

theorem prebuild_evidenceConflicts_nil : evidenceConflicts prebuildArchitecture = [] := by
  decide

theorem prebuild_violatedGoals_nil : violatedGoals prebuildArchitecture = [] := by
  decide

theorem prebuild_prebuildReady : PrebuildReady prebuildArchitecture := by
  apply prebuildReady_of_compact
  · decide
  · decide
  · decide

theorem prebuild_not_aligned : ¬ Aligned prebuildArchitecture := by
  intro h
  have hall : allGoalsSatisfied prebuildArchitecture = true :=
    (allGoalsSatisfied_iff _).2 h
  have hfalse : allGoalsSatisfied prebuildArchitecture = false := by decide
  rw [hfalse] at hall
  simp at hall

/-- The empty architecture is rejected: universal axioms hold vacuously, but
`substantive` fails. This closes the empty-model loophole. -/
theorem empty_reports_substantive :
    Issue.axiomViolation .substantive ∈ diagnosticIssues ({} : Architecture) := by
  decide

theorem emptyArchitecture_not_ok : archOk ({} : Architecture) = false := by
  decide

/-- An invalid connector endpoint is reported as an interface-validity violation. -/
theorem brokenInterface_reported :
    Issue.axiomViolation .interfaceValidity ∈ diagnosticIssues brokenInterfaceValidity := by
  decide

/-- A component with no owner is reported as a component-ownership violation. -/
theorem brokenOwnership_reported :
    Issue.axiomViolation .componentOwner ∈ diagnosticIssues brokenComponentOwner := by
  decide

end Architecture.Examples
