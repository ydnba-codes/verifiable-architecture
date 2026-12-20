import Std
import Lean.Data.Json
import Architecture.Kernel.Axioms
import Architecture.Semantics.Validation
import Architecture.Kernel.Witness

namespace Architecture

open Lean

/-- The layer assigned to module `m`, using the first matching assignment. -/
def moduleLayerOf (A : Architecture) (m : Id) : Option Id :=
  (A.moduleLayers.find? (fun ml => ml.module_ == m)).map ModuleLayer.layer

/-- The rank of layer `l`, if declared. -/
def layerRankOf (A : Architecture) (l : Id) : Option Nat :=
  (A.layers.find? (fun layer => layer.id == l)).map Layer.rank

/-- True when both endpoints resolve to declared layers with ranks and the
target rank is strictly higher than the source rank. -/
def dependencyLayerViolation (A : Architecture) (d : ModuleDependency) : Bool :=
  match moduleLayerOf A d.source, moduleLayerOf A d.target with
  | some sourceLayer, some targetLayer =>
      match layerRankOf A sourceLayer, layerRankOf A targetLayer with
      | some sourceRank, some targetRank => targetRank > sourceRank
      | _, _ => false
  | _, _ => false

/-- Dependencies that violate the layer ordering (higher may only depend on
lower or the same layer). -/
def layerViolations (A : Architecture) : List ModuleDependency :=
  A.moduleDependencies.filter (fun d => dependencyLayerViolation A d)

/-- One-step expansion of a frontier: all distinct dependency targets of the
frontier modules. -/
def expandModules (A : Architecture) (frontier : List Id) : List Id :=
  (frontier.flatMap (fun m =>
    (A.moduleDependencies.filter (fun d => d.source == m)).map
      ModuleDependency.target)).eraseDups

/-- Nodes reachable from `frontier` within at most `n` expansion steps,
including the frontier itself. -/
def reachableWithin (A : Architecture) : Nat → List Id → List Id
  | 0, frontier => frontier.eraseDups
  | n + 1, frontier =>
      (frontier.eraseDups ++ reachableWithin A n (expandModules A frontier)).eraseDups

/-- True when `m` is reachable again after at least one dependency step,
starting from its one-step successors and expanding at most
`A.modules.length + 1` times. -/
def hasDependencyCycleFrom (A : Architecture) (m : Id) : Bool :=
  let successors := expandModules A [m]
  (reachableWithin A (A.modules.length + 1) successors).contains m

/-- Declared modules lying on a dependency cycle. -/
def cyclicModules (A : Architecture) : List Id :=
  (A.modules.map Module.id).filter (fun m => hasDependencyCycleFrom A m)

/-- Module policy: no upward layer dependencies and no dependency cycles. -/
def modulePolicyOk (A : Architecture) : Bool :=
  layerViolations A = [] && cyclicModules A = []

namespace Examples.Modules

open Architecture

/-- A layered, acyclic extension of `baseArchitecture`: web-mod (application,
rank 2) depends on orders-mod (domain, rank 1). -/
def layeredModulesArchitecture : Architecture :=
  { baseArchitecture with
    modules := [⟨"web-mod"⟩, ⟨"orders-mod"⟩]
    layers := [⟨"application", 2⟩, ⟨"domain", 1⟩]
    moduleLayers :=
      [ ⟨"web-mod", "application"⟩
      , ⟨"orders-mod", "domain"⟩ ]
    moduleDependencies := [⟨"web-mod", "orders-mod"⟩] }

theorem layered_no_layer_violations :
    layerViolations layeredModulesArchitecture = [] := by
  decide

theorem layered_no_cycles :
    cyclicModules layeredModulesArchitecture = [] := by
  decide

theorem layered_modulePolicyOk :
    modulePolicyOk layeredModulesArchitecture = true := by
  decide

/-- A reverse dependency orders-mod -> web-mod points from the lower domain
layer (rank 1) to the higher application layer (rank 2). -/
def reverseLayerArchitecture : Architecture :=
  { baseArchitecture with
    modules := [⟨"web-mod"⟩, ⟨"orders-mod"⟩]
    layers := [⟨"application", 2⟩, ⟨"domain", 1⟩]
    moduleLayers :=
      [ ⟨"web-mod", "application"⟩
      , ⟨"orders-mod", "domain"⟩ ]
    moduleDependencies := [⟨"orders-mod", "web-mod"⟩] }

theorem reverse_layer_violation_mem :
    ModuleDependency.mk "orders-mod" "web-mod" ∈
      layerViolations reverseLayerArchitecture := by
  decide

theorem reverse_layer_violation_target :
    "web-mod" ∈ (layerViolations reverseLayerArchitecture).map
      ModuleDependency.target := by
  decide

/-- A two-way dependency cycle between web-mod and orders-mod (both assigned
to the same layer so the failure is due to the cycle alone). -/
def cyclicModulesArchitecture : Architecture :=
  { baseArchitecture with
    modules := [⟨"web-mod"⟩, ⟨"orders-mod"⟩]
    layers := [⟨"application", 2⟩, ⟨"domain", 1⟩]
    moduleLayers :=
      [ ⟨"web-mod", "application"⟩
      , ⟨"orders-mod", "application"⟩ ]
    moduleDependencies :=
      [ ⟨"web-mod", "orders-mod"⟩
      , ⟨"orders-mod", "web-mod"⟩ ] }

theorem cyclic_layerViolations_nil :
    layerViolations cyclicModulesArchitecture = [] := by
  decide

theorem cyclic_web_mem :
    "web-mod" ∈ cyclicModules cyclicModulesArchitecture := by
  decide

theorem cyclic_orders_mem :
    "orders-mod" ∈ cyclicModules cyclicModulesArchitecture := by
  decide

theorem cyclic_modules_eq :
    cyclicModules cyclicModulesArchitecture = ["web-mod", "orders-mod"] := by
  decide

theorem cyclic_modules_nonempty :
    cyclicModules cyclicModulesArchitecture ≠ [] := by
  decide

theorem cyclic_modulePolicyOk_false :
    modulePolicyOk cyclicModulesArchitecture = false := by
  decide

end Examples.Modules

end Architecture
