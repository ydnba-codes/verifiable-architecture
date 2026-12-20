import Std
import Lean.Data.Json
import Architecture.Kernel.Syntax
import Architecture.Semantics.Governance

namespace Architecture

open Lean

/-- A structured mismatch between runtime observations and the declared model. -/
inductive RuntimeIssue where
  | unknownComponent (component : Id)
  | unknownUnit (unit : Id)
  | unplacedObservation (component : Id) (unit : Id)
  | versionMismatch (component : Id) (expected : Nat) (actual : Nat)
  | missingComponent (component : Id)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Reconcile observations against the model. Each observation yields at most
one issue, prioritizing unknown component, unknown unit, unplaced
component/unit pair, and then version mismatch. Every declared component absent
from the observations is reported last as `missingComponent`. -/
def runtimeIssues (A : Architecture)
    (observations : List RuntimeObservation) : List RuntimeIssue :=
  observations.filterMap (fun obs =>
    if !(A.components.contains obs.component) then
      some (.unknownComponent obs.component)
    else if !(A.deploymentUnits.contains obs.unit) then
      some (.unknownUnit obs.unit)
    else if !(A.placements.any (fun p =>
        p.component == obs.component && p.unit == obs.unit)) then
      some (.unplacedObservation obs.component obs.unit)
    else if obs.artifactVersion != A.modelVersion then
      some (.versionMismatch obs.component A.modelVersion obs.artifactVersion)
    else
      none) ++
  (A.components.filter (fun c =>
    !(observations.any (fun obs => obs.component == c)))).map
      RuntimeIssue.missingComponent

namespace Examples.Runtime

open Architecture
open Architecture.Examples.Governance

/-- Matching observations for both components and the declared version are clean. -/
theorem runtime_clean :
    runtimeIssues governedArchitecture
      [⟨"web", "prod-cluster", 1⟩
      , ⟨"orders", "prod-cluster", 1⟩] = [] := by
  decide

theorem runtime_unknown_component :
    runtimeIssues governedArchitecture
      [⟨"ghost", "prod-cluster", 1⟩
      , ⟨"web", "prod-cluster", 1⟩
      , ⟨"orders", "prod-cluster", 1⟩] =
      [.unknownComponent "ghost"] := by
  decide

theorem runtime_unknown_unit :
    runtimeIssues governedArchitecture
      [⟨"web", "qa-cluster", 1⟩
      , ⟨"orders", "prod-cluster", 1⟩] =
      [.unknownUnit "qa-cluster"] := by
  decide

/-- `staging` is a declared unit but has no placement for `web`. -/
def stagedArchitecture : Architecture :=
  { governedArchitecture with deploymentUnits := ["prod-cluster", "staging"] }

theorem runtime_unplaced_observation :
    runtimeIssues stagedArchitecture
      [⟨"web", "staging", 1⟩
      , ⟨"orders", "prod-cluster", 1⟩] =
      [.unplacedObservation "web" "staging"] := by
  decide

theorem runtime_version_mismatch :
    runtimeIssues governedArchitecture
      [⟨"web", "prod-cluster", 2⟩
      , ⟨"orders", "prod-cluster", 1⟩] =
      [.versionMismatch "web" 1 2] := by
  decide

theorem runtime_missing_component :
    runtimeIssues governedArchitecture
      [⟨"web", "prod-cluster", 1⟩] =
      [.missingComponent "orders"] := by
  decide

/-- Observation issues precede missing-component issues. -/
theorem runtime_issue_ordering :
    runtimeIssues governedArchitecture
      [⟨"web", "prod-cluster", 2⟩] =
      [.versionMismatch "web" 1 2, .missingComponent "orders"] := by
  decide

end Examples.Runtime

end Architecture
