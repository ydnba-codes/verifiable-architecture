import Std
import Lean.Data.Json
import Architecture.Kernel.Syntax

namespace Architecture

open Lean

/-- The kernel axioms. Each is an independent foundational commitment. -/
inductive KernelAxiom where
  /-- Identifiers are unique within each entity sort. -/
  | uniqueIds
  /-- Every component has exactly one accountable owner. -/
  | componentOwner
  /-- Ports belong to declared components; connectors join a required port to a provided port (self-connectors are permitted). -/
  | interfaceValidity
  /-- Every store has exactly one owning component; only the owner writes directly; reads are valid. -/
  | dataSovereignty
  /-- Every component is placed in at least one declared deployment unit. -/
  | deploymentTotal
  /-- Every goal has exactly one accountable owner. -/
  | goalOwner
  /-- Every goal has at least one measurable scenario, and every scenario belongs to a goal. -/
  | goalMeasurable
  /-- Every scenario has at least one fitness function; verification records reference declared scenarios. -/
  | verificationGrounded
  /-- Every architecture decision has exactly one accountable owner. -/
  | decisionOwner
  /-- The description is non-vacuous: at least one component and at least one goal. -/
  | substantive
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

def kernelAxioms : List KernelAxiom :=
  [ .uniqueIds
  , .componentOwner
  , .interfaceValidity
  , .dataSovereignty
  , .deploymentTotal
  , .goalOwner
  , .goalMeasurable
  , .verificationGrounded
  , .decisionOwner
  , .substantive
  ]

def KernelAxiom.label : KernelAxiom → String
  | .uniqueIds => "unique-identifiers"
  | .componentOwner => "component-ownership"
  | .interfaceValidity => "interface-validity"
  | .dataSovereignty => "data-sovereignty"
  | .deploymentTotal => "deployment-totality"
  | .goalOwner => "goal-ownership"
  | .goalMeasurable => "goal-measurability"
  | .verificationGrounded => "verification-grounding"
  | .decisionOwner => "decision-ownership"
  | .substantive => "substantive-description"

/-- True when every element of the list occurs exactly once. -/
def noDuplicates (xs : List Id) : Bool :=
  xs.all (fun x => xs.count x == 1)

/-- Number of ownership entries whose subject is `subject`. -/
def ownerCount (entries : List OwnerOf) (subject : Id) : Nat :=
  (entries.filter (fun e => e.subject == subject)).length

/-- True when `subject` has exactly one owner in `entries`. -/
def exactlyOneOwner (entries : List OwnerOf) (subject : Id) : Bool :=
  ownerCount entries subject == 1

/-- Owner of `subject`, if one is recorded. -/
def findOwner (entries : List OwnerOf) (subject : Id) : Option Id :=
  (entries.find? (fun e => e.subject == subject)).map (fun e => e.owner)

/-- Identifier uniqueness across every entity sort that has its own identifier. -/
def uniqueIds (A : Architecture) : Bool :=
  noDuplicates A.components &&
  noDuplicates (A.ports.map Port.id) &&
  noDuplicates (A.connectors.map Connector.id) &&
  noDuplicates (A.stores.map DataStore.id) &&
  noDuplicates A.deploymentUnits &&
  noDuplicates (A.goals.map Goal.id) &&
  noDuplicates (A.scenarios.map Scenario.id) &&
  noDuplicates (A.fitnessFunctions.map FitnessFunction.id) &&
  noDuplicates (A.decisions.map Decision.id)

/-- Every component has exactly one accountable owner, and every ownership
entry names a declared component. -/
def componentOwner (A : Architecture) : Bool :=
  A.components.all (fun c => exactlyOneOwner A.componentOwners c) &&
  A.componentOwners.all (fun e => A.components.contains e.subject)

/-- Ports belong to declared components and connectors have well-typed endpoints.
Endpoint components need not be distinct; this axiom permits self-connectors. -/
def interfaceValidity (A : Architecture) : Bool :=
  A.ports.all (fun p => A.components.contains p.owner) &&
  A.connectors.all (fun k =>
    A.ports.any (fun p => p.id == k.client && p.direction == .required) &&
    A.ports.any (fun p => p.id == k.server && p.direction == .provided))

/-- Single ownership, single writer, and referential validity for data access. -/
def dataSovereignty (A : Architecture) : Bool :=
  A.stores.all (fun s =>
    exactlyOneOwner A.storeOwners s.id &&
    match findOwner A.storeOwners s.id with
    | some o => A.components.contains o
    | none => false) &&
  A.storeOwners.all (fun e => A.stores.any (fun s => s.id == e.subject)) &&
  A.writes.all (fun w =>
    A.components.contains w.writer &&
    A.stores.any (fun s => s.id == w.store) &&
    match findOwner A.storeOwners w.store with
    | some o => o == w.writer
    | none => false) &&
  A.reads.all (fun r =>
    A.components.contains r.reader &&
    A.stores.any (fun s => s.id == r.store))

/-- Every component is deployed in a declared unit, and placements are valid. -/
def deploymentTotal (A : Architecture) : Bool :=
  A.components.all (fun c =>
    A.placements.any (fun p => p.component == c && A.deploymentUnits.contains p.unit)) &&
  A.placements.all (fun p =>
    A.components.contains p.component && A.deploymentUnits.contains p.unit)

/-- Every goal has exactly one accountable owner, and every goal-ownership
entry names a declared goal. -/
def goalOwner (A : Architecture) : Bool :=
  A.goals.all (fun g => exactlyOneOwner A.goalOwners g.id) &&
  A.goalOwners.all (fun e => A.goals.any (fun g => g.id == e.subject))

/-- Every goal is grounded in a scenario, and every scenario is attached to a goal. -/
def goalMeasurable (A : Architecture) : Bool :=
  A.goals.all (fun g => A.scenarios.any (fun s => s.goal == g.id)) &&
  A.scenarios.all (fun s => A.goals.any (fun g => g.id == s.goal))

/-- Every scenario has a verification mechanism; records refer to declared scenarios. -/
def verificationGrounded (A : Architecture) : Bool :=
  A.scenarios.all (fun s => A.fitnessFunctions.any (fun f => f.scenario == s.id)) &&
  A.fitnessFunctions.all (fun f => A.scenarios.any (fun s => s.id == f.scenario)) &&
  A.assessments.all (fun a => A.scenarios.any (fun s => s.id == a.scenario))

/-- Every architecture decision has exactly one accountable owner, and every
decision-ownership entry names a declared decision. -/
def decisionOwner (A : Architecture) : Bool :=
  A.decisions.all (fun d => exactlyOneOwner A.decisionOwners d.id) &&
  A.decisionOwners.all (fun e => A.decisions.any (fun d => d.id == e.subject))

/-- Non-vacuity: a meaningful architecture description declares at least one
component and at least one goal. Together with the other axioms this yields
at least one component owner, deployment unit, goal owner, scenario, and
fitness function. Decisions are not forced to exist: zero decisions satisfies
`decisionOwner` vacuously, and if a decision exists it has one owner. -/
def substantive (A : Architecture) : Bool :=
  !A.components.isEmpty && !A.goals.isEmpty

/-- Decidable interpretation of a kernel axiom on a finite architecture. -/
def checkAxiom : KernelAxiom → Architecture → Bool
  | .uniqueIds, A => uniqueIds A
  | .componentOwner, A => componentOwner A
  | .interfaceValidity, A => interfaceValidity A
  | .dataSovereignty, A => dataSovereignty A
  | .deploymentTotal, A => deploymentTotal A
  | .goalOwner, A => goalOwner A
  | .goalMeasurable, A => goalMeasurable A
  | .verificationGrounded, A => verificationGrounded A
  | .decisionOwner, A => decisionOwner A
  | .substantive, A => substantive A

/-- Object-language satisfaction: architecture `A` satisfies kernel axiom `ax`. -/
def Holds (ax : KernelAxiom) (A : Architecture) : Prop :=
  checkAxiom ax A = true

/-- An architecture is well-formed when it satisfies every kernel axiom. -/
def WellFormed (A : Architecture) : Prop :=
  ∀ ax ∈ kernelAxioms, Holds ax A

/-- Executable form of `WellFormed`. -/
def kernelOk (A : Architecture) : Bool :=
  kernelAxioms.all (fun ax => checkAxiom ax A)

/-- Kernel axioms violated by `A`, in declaration order. -/
def kernelViolations (A : Architecture) : List KernelAxiom :=
  kernelAxioms.filter (fun ax => !checkAxiom ax A)

theorem kernelOk_eq_true_iff (A : Architecture) :
    kernelOk A = true ↔ WellFormed A := by
  simp [kernelOk, WellFormed, Holds, List.all_eq_true]

theorem mem_kernelViolations {A : Architecture} {ax : KernelAxiom} :
    ax ∈ kernelViolations A ↔ ax ∈ kernelAxioms ∧ ¬ Holds ax A := by
  simp [kernelViolations, Holds, List.mem_filter]

theorem kernelViolations_eq_nil_iff (A : Architecture) :
    kernelViolations A = [] ↔ WellFormed A := by
  rw [← kernelOk_eq_true_iff]
  constructor
  · intro h
    rw [kernelOk, List.all_eq_true]
    intro ax hax
    cases hc : checkAxiom ax A with
    | true => rfl
    | false =>
      have hmem : ax ∈ kernelViolations A := by
        simp [kernelViolations, hc, hax]
      rw [h] at hmem
      simp at hmem
  · intro hk
    have hwf : WellFormed A := (kernelOk_eq_true_iff A).1 hk
    apply List.eq_nil_iff_forall_not_mem.2
    intro ax hmem
    have h1 := (mem_kernelViolations).1 hmem
    exact h1.2 (hwf ax h1.1)

theorem wellFormed_iff_kernelViolations_eq_nil (A : Architecture) :
    WellFormed A ↔ kernelViolations A = [] :=
  (kernelViolations_eq_nil_iff A).symm

/-- A well-formed architecture satisfies every kernel axiom by construction. -/
theorem wellFormed_holds {A : Architecture} (h : WellFormed A) {ax : KernelAxiom}
    (hax : ax ∈ kernelAxioms) : Holds ax A :=
  h ax hax

/-- The kernel is closed under definitional unfolding: no extra axioms are used. -/
theorem holds_iff_check (ax : KernelAxiom) (A : Architecture) :
    Holds ax A ↔ checkAxiom ax A = true :=
  Iff.rfl

end Architecture
