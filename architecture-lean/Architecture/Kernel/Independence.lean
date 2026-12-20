import Std
import Architecture.Kernel.Axioms
import Architecture.Kernel.Witness

namespace Architecture

/-- Every kernel axiom except `ax` holds in `A`. -/
def checkAllExcept (ax : KernelAxiom) (A : Architecture) : Bool :=
  (kernelAxioms.filter (fun b => b != ax)).all (fun b => checkAxiom b A)

/-- Executable independence witness: all other axioms hold and `ax` fails. -/
def isIndependenceWitness (ax : KernelAxiom) (A : Architecture) : Bool :=
  checkAllExcept ax A && !checkAxiom ax A

/-- Semantic notion of independence for a kernel axiom. -/
def Independent (ax : KernelAxiom) : Prop :=
  ∃ A : Architecture,
    (∀ b ∈ kernelAxioms, b ≠ ax → Holds b A) ∧ ¬ Holds ax A

theorem isIndependenceWitness_iff (ax : KernelAxiom) (A : Architecture) :
    isIndependenceWitness ax A = true ↔
      (∀ b ∈ kernelAxioms, b ≠ ax → Holds b A) ∧ ¬ Holds ax A := by
  constructor
  · intro h
    unfold isIndependenceWitness at h
    rw [Bool.and_eq_true] at h
    rcases h with ⟨hothers, hfail⟩
    constructor
    · intro b hb hne
      unfold checkAllExcept at hothers
      rw [List.all_eq_true] at hothers
      have hmem : b ∈ kernelAxioms.filter (fun x => x != ax) := by
        rw [List.mem_filter]
        exact ⟨hb, by simp [bne_iff_ne, hne]⟩
      exact hothers b hmem
    · intro hholds
      unfold Holds at hholds
      rw [hholds] at hfail
      simp at hfail
  · intro h
    unfold isIndependenceWitness
    rw [Bool.and_eq_true]
    constructor
    · unfold checkAllExcept
      rw [List.all_eq_true]
      intro b hb
      rw [List.mem_filter] at hb
      have hne : b ≠ ax := by
        intro heq
        subst heq
        simp at hb
      exact h.1 b hb.1 hne
    · cases hc : checkAxiom ax A with
      | true =>
        have hholds : Holds ax A := hc
        exact absurd hholds h.2
      | false => rfl

theorem independent_of_witness {ax : KernelAxiom} {A : Architecture}
    (h : isIndependenceWitness ax A = true) : Independent ax :=
  ⟨A, (isIndependenceWitness_iff ax A).1 h⟩

/-- Duplicate the client port's identifier. Only `uniqueIds` fails. -/
def brokenUniqueIds : Architecture :=
  { baseArchitecture with
    ports := baseArchitecture.ports ++ [⟨"web.orders.req", "web", .required⟩] }

/-- Remove the web component's owner. Only `componentOwner` fails. -/
def brokenComponentOwner : Architecture :=
  { baseArchitecture with
    componentOwners := [⟨"orders", "team-orders"⟩] }

/-- Point a connector's server endpoint at a required port. Only `interfaceValidity` fails. -/
def brokenInterfaceValidity : Architecture :=
  { baseArchitecture with
    connectors := [⟨"web-to-orders", "web.orders.req", "web.orders.req", .sync⟩] }

/-- Let a non-owner write directly to the store. Only `dataSovereignty` fails. -/
def brokenDataSovereignty : Architecture :=
  { baseArchitecture with
    writes := baseArchitecture.writes ++ [⟨"web", "orders.db"⟩] }

/-- Leave one component unplaced. Only `deploymentTotal` fails. -/
def brokenDeploymentTotal : Architecture :=
  { baseArchitecture with
    placements := [⟨"web", "prod-cluster"⟩] }

/-- Remove the goal's owner. Only `goalOwner` fails. -/
def brokenGoalOwner : Architecture :=
  { baseArchitecture with
    goalOwners := [] }

/-- Add a properly owned goal that has no measurable scenario.
Only `goalMeasurable` fails. -/
def brokenGoalMeasurable : Architecture :=
  { baseArchitecture with
    goals := baseArchitecture.goals ++ [⟨"audit-trail", .important⟩]
    goalOwners := baseArchitecture.goalOwners ++ [⟨"audit-trail", "team-compliance"⟩] }

/-- Remove the only fitness function for the scenario.
Only `verificationGrounded` fails. -/
def brokenVerificationGrounded : Architecture :=
  { baseArchitecture with
    fitnessFunctions := [] }

/-- Add a decision with no owner. Only `decisionOwner` fails. -/
def brokenDecisionOwner : Architecture :=
  { baseArchitecture with
    decisions := baseArchitecture.decisions ++ [⟨"d-new"⟩] }

/-- The empty architecture satisfies every universal/conditional axiom
vacuously but has no components and no goals. Only `substantive` fails. -/
def emptyArchitecture : Architecture := {}

theorem independent_uniqueIds : Independent .uniqueIds :=
  independent_of_witness (ax := .uniqueIds) (A := brokenUniqueIds) (by decide)

theorem independent_componentOwner : Independent .componentOwner :=
  independent_of_witness (ax := .componentOwner) (A := brokenComponentOwner) (by decide)

theorem independent_interfaceValidity : Independent .interfaceValidity :=
  independent_of_witness (ax := .interfaceValidity) (A := brokenInterfaceValidity) (by decide)

theorem independent_dataSovereignty : Independent .dataSovereignty :=
  independent_of_witness (ax := .dataSovereignty) (A := brokenDataSovereignty) (by decide)

theorem independent_deploymentTotal : Independent .deploymentTotal :=
  independent_of_witness (ax := .deploymentTotal) (A := brokenDeploymentTotal) (by decide)

theorem independent_goalOwner : Independent .goalOwner :=
  independent_of_witness (ax := .goalOwner) (A := brokenGoalOwner) (by decide)

theorem independent_goalMeasurable : Independent .goalMeasurable :=
  independent_of_witness (ax := .goalMeasurable) (A := brokenGoalMeasurable) (by decide)

theorem independent_verificationGrounded : Independent .verificationGrounded :=
  independent_of_witness (ax := .verificationGrounded) (A := brokenVerificationGrounded) (by decide)

theorem independent_decisionOwner : Independent .decisionOwner :=
  independent_of_witness (ax := .decisionOwner) (A := brokenDecisionOwner) (by decide)

theorem independent_substantive : Independent .substantive :=
  independent_of_witness (ax := .substantive) (A := emptyArchitecture) (by decide)

/-- **Independence theorem.** Every kernel axiom is independent of all the others. -/
theorem kernel_independent :
    ∀ ax ∈ kernelAxioms, Independent ax := by
  intro ax hax
  simp only [kernelAxioms, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact independent_uniqueIds
  · exact independent_componentOwner
  · exact independent_interfaceValidity
  · exact independent_dataSovereignty
  · exact independent_deploymentTotal
  · exact independent_goalOwner
  · exact independent_goalMeasurable
  · exact independent_verificationGrounded
  · exact independent_decisionOwner
  · exact independent_substantive

/-- Removing any single axiom strictly enlarges the class of admitted descriptions:
there is a model of the remaining axioms rejected by the removed one. -/
theorem removing_any_axiom_enlarges_models (ax : KernelAxiom) (hax : ax ∈ kernelAxioms) :
    ∃ A : Architecture,
      (∀ b ∈ kernelAxioms, b ≠ ax → Holds b A) ∧ ¬ Holds ax A :=
  kernel_independent ax hax

end Architecture
