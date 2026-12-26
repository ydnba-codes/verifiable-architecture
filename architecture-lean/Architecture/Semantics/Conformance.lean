import Std
import Lean.Data.Json
import Architecture.Kernel.Axioms
import Architecture.Semantics.Contracts
import Architecture.Kernel.Witness

namespace Architecture

open Lean

/-- A code-to-architecture conformance violation found in extracted facts. -/
inductive ConformanceIssue where
  | undeclaredComponent (component : Id)
  | undeclaredModuleDependency (source target : Id)
  | undeclaredStoreWrite (writer store : Id)
  | undeclaredStoreRead (reader store : Id)
  | undeclaredPort (port owner : Id)
  | contractVersionDrift (port : Id) (expectedName actualName : Id)
      (expectedMajor expectedMinor actualMajor actualMinor : Nat)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Compare extracted facts against a declared specification architecture. -/
def conformanceIssues (spec extracted : Architecture) : List ConformanceIssue :=
  (extracted.components.filter (fun c => !spec.components.contains c)).map
      .undeclaredComponent ++
  (extracted.moduleDependencies.filter
      (fun d => !spec.moduleDependencies.contains d)).map
    (fun d => .undeclaredModuleDependency d.source d.target) ++
  (extracted.writes.filter (fun w => !spec.writes.contains w)).map
    (fun w => .undeclaredStoreWrite w.writer w.store) ++
  (extracted.reads.filter (fun r => !spec.reads.contains r)).map
    (fun r => .undeclaredStoreRead r.reader r.store) ++
  (extracted.ports.filter (fun p => !spec.ports.any
      (fun sp => sp.id == p.id && sp.owner == p.owner &&
        sp.direction == p.direction))).map
    (fun p => .undeclaredPort p.id p.owner) ++
  extracted.portContracts.filterMap (fun ec =>
    match portContractFor spec ec.port with
    | none => none
    | some sc =>
        if contractsCompatible sc ec && sc.name == ec.name &&
            sc.major == ec.major && sc.minor == ec.minor then none
        else some (.contractVersionDrift ec.port sc.name ec.name sc.major
          sc.minor ec.major ec.minor))

/-- True when no extracted fact is undeclared or drifted relative to `spec`. -/
def conforms (spec extracted : Architecture) : Bool :=
  conformanceIssues spec extracted == []

/-- Summary counts and issues for a conformance check. -/
structure ConformanceReport where
  specComponents : Nat
  extractedComponents : Nat
  issues : List ConformanceIssue
  conforms : Bool
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Build a conformance report for `extracted` against `spec`. -/
def conformanceReport (spec extracted : Architecture) : ConformanceReport where
  specComponents := spec.components.length
  extractedComponents := extracted.components.length
  issues := conformanceIssues spec extracted
  conforms := conforms spec extracted

namespace Examples.Conformance

open Architecture

/-- A trimmed extraction containing only facts declared in `baseArchitecture`. -/
def conformingExtracted : Architecture :=
  { baseArchitecture with
    components := ["web"]
    ports := [⟨"web.orders.req", "web", .required⟩]
    writes := [⟨"orders", "orders.db"⟩]
    reads := [⟨"orders", "orders.db"⟩] }

theorem conforming_subset_conforms :
    conforms baseArchitecture conformingExtracted = true := by
  decide

/-- Extraction in which `web` writes directly to the orders-owned store. -/
def rogueWriteExtracted : Architecture :=
  { baseArchitecture with writes := [⟨"web", "orders.db"⟩] }

theorem rogueWrite_caught :
    ConformanceIssue.undeclaredStoreWrite "web" "orders.db" ∈
      conformanceIssues baseArchitecture rogueWriteExtracted := by
  decide

/-- Extraction containing a module import absent from the specification. -/
def undeclaredImportExtracted : Architecture :=
  { baseArchitecture with
    moduleDependencies := [⟨"web", "billing"⟩] }

theorem undeclaredModuleDependency_caught :
    ConformanceIssue.undeclaredModuleDependency "web" "billing" ∈
      conformanceIssues baseArchitecture undeclaredImportExtracted := by
  decide

/-- Specification declaring version `orders-api 1.2` on the orders port. -/
def contractSpecArchitecture : Architecture :=
  { baseArchitecture with
    portContracts := [⟨"orders.api.prov", "orders-api", 1, 2⟩] }

/-- Extraction drifting to major version `2.0` on the same port. -/
def driftedContractExtracted : Architecture :=
  { baseArchitecture with
    portContracts := [⟨"orders.api.prov", "orders-api", 2, 0⟩] }

theorem contractDrift_caught :
    ConformanceIssue.contractVersionDrift "orders.api.prov" "orders-api"
        "orders-api" 1 2 2 0 ∈
      conformanceIssues contractSpecArchitecture driftedContractExtracted := by
  decide

end Examples.Conformance

end Architecture
