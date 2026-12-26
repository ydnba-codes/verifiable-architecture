import Std
import Lean.Data.Json
import Architecture.Kernel.Axioms
import Architecture.Semantics.Contracts
import Architecture.Semantics.Security
import Architecture.Kernel.Witness

namespace Architecture

open Lean

/-- A mapping from a concrete identifier to the abstract identifier it refines. -/
structure IdMapping where
  concrete : Id
  abstract : Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- How concrete components, stores, and deployment units map to abstract ones. -/
structure RefinementMap where
  componentMap : List IdMapping := []
  storeMap : List IdMapping := []
  unitMap : List IdMapping := []
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The abstract identifier that concrete `c` maps to, using the first match. -/
def lookupMapping (ms : List IdMapping) (c : Id) : Option Id :=
  (ms.find? (fun m => m.concrete == c)).map IdMapping.abstract

/-- A way in which a concrete architecture may fail to refine an abstract one. -/
inductive RefinementIssue where
  | unmappedComponent (concrete : Id)
  | unknownAbstractComponent (concrete abstract : Id)
  | unmappedStore (concrete : Id)
  | unknownAbstractStore (concrete abstract : Id)
  | writeSovereigntyBroken (concreteWriter concreteStore abstractWriter abstractStore : Id)
  | unmappedUnit (concrete : Id)
  | unknownAbstractUnit (concrete abstract : Id)
  | unreflectedPlacement (concreteComponent concreteUnit : Id)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Refinement issues for one concrete component. -/
def componentMappingIssues (abstract : Architecture) (m : RefinementMap)
    (c : Id) : List RefinementIssue :=
  match lookupMapping m.componentMap c with
  | none => [.unmappedComponent c]
  | some a =>
      if abstract.components.contains a then []
      else [.unknownAbstractComponent c a]

/-- Refinement issues for one concrete store. -/
def storeMappingIssues (abstract : Architecture) (m : RefinementMap)
    (s : Id) : List RefinementIssue :=
  match lookupMapping m.storeMap s with
  | none => [.unmappedStore s]
  | some a =>
      if abstract.stores.any (fun t => t.id == a) then []
      else [.unknownAbstractStore s a]

/-- Refinement issues for one concrete write: the mapped writer must own the
mapped store in the abstract architecture. Unmapped endpoints are reported
with the corresponding unmapped issue. -/
def writeRefinementIssues (abstract : Architecture) (m : RefinementMap)
    (w : WriteAccess) : List RefinementIssue :=
  match lookupMapping m.componentMap w.writer,
      lookupMapping m.storeMap w.store with
  | some aw, some as_ =>
      if findOwner abstract.storeOwners as_ = some aw then []
      else [.writeSovereigntyBroken w.writer w.store aw as_]
  | none, some _ => [.unmappedComponent w.writer]
  | some _, none => [.unmappedStore w.store]
  | none, none => [.unmappedComponent w.writer, .unmappedStore w.store]

/-- Refinement issues for one concrete deployment unit. -/
def unitMappingIssues (abstract : Architecture) (m : RefinementMap)
    (u : Id) : List RefinementIssue :=
  match lookupMapping m.unitMap u with
  | none => [.unmappedUnit u]
  | some a =>
      if abstract.deploymentUnits.contains a then []
      else [.unknownAbstractUnit u a]

/-- Refinement issues for one concrete placement: its image must be a
placement of the abstract architecture. -/
def placementRefinementIssues (abstract : Architecture) (m : RefinementMap)
    (p : Placement) : List RefinementIssue :=
  match lookupMapping m.componentMap p.component,
      lookupMapping m.unitMap p.unit with
  | some ac, some au =>
      if abstract.placements.any (fun q => q.component == ac && q.unit == au) then []
      else [.unreflectedPlacement p.component p.unit]
  | _, _ => []

/-- All ways in which `concrete` fails to refine `abstract` under `m`, in
component, store, write, unit, then placement order. -/
def refinementIssues (concrete abstract : Architecture) (m : RefinementMap) :
    List RefinementIssue :=
  (concrete.components.flatMap (componentMappingIssues abstract m)) ++
    (concrete.stores.flatMap (fun s => storeMappingIssues abstract m s.id)) ++
    (concrete.writes.flatMap (writeRefinementIssues abstract m)) ++
    (concrete.deploymentUnits.flatMap (unitMappingIssues abstract m)) ++
    (concrete.placements.flatMap (placementRefinementIssues abstract m))

/-- True when `concrete` refines `abstract` under `m` with no issues. -/
def refines (concrete abstract : Architecture) (m : RefinementMap) : Bool :=
  refinementIssues concrete abstract m == []

/-- A way in which a one-step migration may be unsafe. -/
inductive MigrationSafetyIssue where
  | beforeNotWellFormed
  | afterNotWellFormed
  | breakingPortRemoval (port : Id)
  | breakingContractChange (port : Id)
  | unmigratedStoreOwnerChange (store oldOwner newOwner : Id)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- True when some connector in `after` still requires `portId`. -/
def portStillRequiredIn (after : Architecture) (portId : Id) : Bool :=
  after.connectors.any (fun k => k.server == portId)

/-- Breaking provided-port removals between `before` and `after`. -/
def breakingPortRemovalIssues (before after : Architecture) :
    List MigrationSafetyIssue :=
  before.ports.flatMap (fun p =>
    if p.direction == .provided && portStillRequiredIn after p.id &&
        !(after.ports.any (fun q => q.id == p.id && q.direction == .provided)) then
      [.breakingPortRemoval p.id]
    else [])

/-- Breaking provided-port contract changes between `before` and `after`. -/
def breakingContractChangeIssues (before after : Architecture) :
    List MigrationSafetyIssue :=
  before.ports.flatMap (fun p =>
    if p.direction == .provided then
      match portContractFor before p.id, portContractFor after p.id with
      | some cBefore, some cAfter =>
          if contractsCompatible cBefore cAfter then []
          else [.breakingContractChange p.id]
      | _, _ => []
    else [])

/-- Store-owner changes not covered by an in-progress or complete migration. -/
def unmigratedStoreOwnerIssues (before after : Architecture) :
    List MigrationSafetyIssue :=
  before.stores.flatMap (fun s =>
    if after.stores.any (fun t => t.id == s.id) then
      match findOwner before.storeOwners s.id,
          findOwner after.storeOwners s.id with
      | some o1, some o2 =>
          if o1 == o2 then []
          else if after.migrations.any (fun mig =>
              mig.fromComponent == o1 && mig.toComponent == o2 &&
                (mig.status == .inProgress || mig.status == .complete)) then []
          else [.unmigratedStoreOwnerChange s.id o1 o2]
      | _, _ => []
    else [])

/-- All safety issues for a single expand-and-contract migration step. -/
def safeMigrationStepIssues (before after : Architecture) :
    List MigrationSafetyIssue :=
  (if kernelOk before then [] else [.beforeNotWellFormed]) ++
    (if kernelOk after then [] else [.afterNotWellFormed]) ++
    (breakingPortRemovalIssues before after) ++
    (breakingContractChangeIssues before after) ++
    (unmigratedStoreOwnerIssues before after)

/-- True when the single migration step `before` to `after` is safe. -/
def safeMigrationStep (before after : Architecture) : Bool :=
  safeMigrationStepIssues before after == []

/-- True when every step of the migration plan is safe, and a singleton plan
is well-formed. -/
def safeMigrationPlan : List Architecture → Bool
  | [] => true
  | [A] => kernelOk A
  | A :: B :: rest => safeMigrationStep A B && safeMigrationPlan (B :: rest)

namespace Examples.Refinement

open Architecture

/-- Concrete architecture obtained by splitting `orders` into `orders-api`
and `orders-worker`. -/
def refinedOrdersArchitecture : Architecture :=
  { baseArchitecture with
    components := ["web", "orders-api", "orders-worker"]
    componentOwners :=
      [ ⟨"web", "team-web"⟩
      , ⟨"orders-api", "team-orders"⟩
      , ⟨"orders-worker", "team-orders"⟩ ]
    ports :=
      [ ⟨"web.orders.req", "web", .required⟩
      , ⟨"orders.api.prov", "orders-api", .provided⟩ ]
    writes := [ ⟨"orders-api", "orders.db"⟩ ]
    reads := [ ⟨"orders-api", "orders.db"⟩ ]
    placements :=
      [ ⟨"web", "prod-cluster"⟩
      , ⟨"orders-api", "prod-cluster"⟩
      , ⟨"orders-worker", "prod-cluster"⟩ ] }

def ordersRefinementMap : RefinementMap where
  componentMap :=
    [ ⟨"web", "web"⟩
    , ⟨"orders-api", "orders"⟩
    , ⟨"orders-worker", "orders"⟩ ]
  storeMap := [ ⟨"orders.db", "orders.db"⟩ ]
  unitMap := [ ⟨"prod-cluster", "prod-cluster"⟩ ]

theorem valid_refines :
    refines refinedOrdersArchitecture baseArchitecture ordersRefinementMap =
      true := by
  decide

theorem valid_refinementIssues_nil :
    refinementIssues refinedOrdersArchitecture baseArchitecture
      ordersRefinementMap = [] := by
  decide

/-- Broken variant: `orders-api` is mapped to `web`, which does not own the
abstract `orders.db` store. -/
def brokenRefinementMap : RefinementMap where
  componentMap :=
    [ ⟨"web", "web"⟩
    , ⟨"orders-api", "web"⟩
    , ⟨"orders-worker", "orders"⟩ ]
  storeMap := [ ⟨"orders.db", "orders.db"⟩ ]
  unitMap := [ ⟨"prod-cluster", "prod-cluster"⟩ ]

theorem broken_refines_false :
    refines refinedOrdersArchitecture baseArchitecture brokenRefinementMap =
      false := by
  decide

theorem broken_writeSovereignty_mem :
    RefinementIssue.writeSovereigntyBroken "orders-api" "orders.db"
        "web" "orders.db" ∈
      refinementIssues refinedOrdersArchitecture baseArchitecture
        brokenRefinementMap := by
  decide

/-- Architecture at contract version 1.2 for the provided orders API port. -/
def contractV12Architecture : Architecture :=
  { baseArchitecture with
    portContracts :=
      [ ⟨"web.orders.req", "orders-api", 1, 1⟩
      , ⟨"orders.api.prov", "orders-api", 1, 2⟩ ] }

/-- Expanded architecture at minor contract version 1.3. -/
def contractV13Architecture : Architecture :=
  { baseArchitecture with
    portContracts :=
      [ ⟨"web.orders.req", "orders-api", 1, 1⟩
      , ⟨"orders.api.prov", "orders-api", 1, 3⟩ ] }

/-- Contracted final architecture, again at minor contract version 1.3. -/
def contractFinalArchitecture : Architecture :=
  { contractV13Architecture with modelVersion := 2 }

/-- Two-step expand-and-contract plan: 1.2, then 1.3, then contracted 1.3. -/
def safeMigrationExamplePlan : List Architecture :=
  [contractV12Architecture, contractV13Architecture, contractFinalArchitecture]

theorem safeMigration_twoStep_plan :
    safeMigrationPlan safeMigrationExamplePlan = true := by
  decide

theorem safeMigration_minorBump_step :
    safeMigrationStep contractV12Architecture contractV13Architecture =
      true := by
  decide

/-- Unsafe variant: the provided port contract jumps to major version 2.0. -/
def contractV20Architecture : Architecture :=
  { baseArchitecture with
    portContracts :=
      [ ⟨"web.orders.req", "orders-api", 1, 1⟩
      , ⟨"orders.api.prov", "orders-api", 2, 0⟩ ] }

theorem unsafeMajor_breakingContractChange_mem :
    MigrationSafetyIssue.breakingContractChange "orders.api.prov" ∈
      safeMigrationStepIssues contractV12Architecture contractV20Architecture := by
  decide

theorem unsafeMajor_safeMigrationStep_false :
    safeMigrationStep contractV12Architecture contractV20Architecture =
      false := by
  decide

/-- Unsafe variant: `orders.db` ownership moves from `orders` to `web`
with no migration record covering the change. -/
def ownerSwappedArchitecture : Architecture :=
  { contractV12Architecture with
    storeOwners := [ ⟨"orders.db", "web"⟩ ]
    writes := [ ⟨"web", "orders.db"⟩ ]
    reads := [ ⟨"web", "orders.db"⟩ ] }

theorem unsafeOwnerSwap_unmigrated_mem :
    MigrationSafetyIssue.unmigratedStoreOwnerChange "orders.db" "orders" "web" ∈
      safeMigrationStepIssues contractV12Architecture ownerSwappedArchitecture := by
  decide

theorem unsafeOwnerSwap_safeMigrationStep_false :
    safeMigrationStep contractV12Architecture ownerSwappedArchitecture =
      false := by
  decide

end Examples.Refinement

end Architecture
