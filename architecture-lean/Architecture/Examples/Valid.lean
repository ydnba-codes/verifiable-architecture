import Std
import Architecture.Kernel.Witness
import Architecture.Semantics.Diagnostics

namespace Architecture.Examples

open Architecture

theorem base_diagnosticIssues_nil : diagnosticIssues baseArchitecture = [] := by
  decide

theorem base_archOk : archOk baseArchitecture = true := by
  decide

theorem base_aligned : Aligned baseArchitecture :=
  ((archOk_eq_true_iff baseArchitecture).1 base_archOk).2

theorem base_wellFormed : WellFormed baseArchitecture :=
  ((archOk_eq_true_iff baseArchitecture).1 base_archOk).1

theorem base_prebuildReady : PrebuildReady baseArchitecture := by
  apply prebuildReady_of_compact
  · decide
  · decide
  · decide

/-- The reference architecture has exactly one goal, and it is satisfied. -/
theorem base_goal_satisfied :
    GoalSatisfied baseArchitecture "checkout-correctness" := by
  unfold GoalSatisfied
  decide

end Architecture.Examples
