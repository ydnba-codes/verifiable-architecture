import Std
import Architecture.Kernel.Axioms
import Architecture.Kernel.Witness

namespace Architecture

/-- The reference architecture satisfies every kernel axiom. -/
theorem baseArchitecture_wellFormed : WellFormed baseArchitecture := by
  rw [← kernelOk_eq_true_iff]
  decide

/-- Executable check agrees: the reference architecture has no kernel violations. -/
theorem baseArchitecture_no_violations : kernelViolations baseArchitecture = [] := by
  decide

/-- **Consistency theorem.** The kernel axiom set has a nonempty model. -/
theorem kernel_consistent : ∃ A : Architecture, WellFormed A :=
  ⟨baseArchitecture, baseArchitecture_wellFormed⟩

/-- Stronger form: a model exists in which every kernel axiom holds and no
kernel axiom is violated. -/
theorem kernel_consistent_no_violations :
    ∃ A : Architecture, WellFormed A ∧ kernelViolations A = [] :=
  ⟨baseArchitecture, baseArchitecture_wellFormed, baseArchitecture_no_violations⟩

end Architecture
