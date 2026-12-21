import Std
import Lean.Data.Json
import Architecture.Kernel.Syntax
import Architecture.Semantics.Policy

namespace Architecture

open Lean

/-- A structured mismatch between runtime observations and the declared model. -/
inductive RuntimeIssue where
  | unknownComponent (component : Id)
  | unknownUnit (unit : Id)
  | unplacedObservation (component : Id) (unit : Id)
  | versionMismatch (component : Id) (expected : Nat) (actual : Nat)
  | digestMismatch (component : Id) (expected : String) (actual : String)
  | environmentMismatch (component : Id) (unit : Id) (expected : Id) (actual : Id)
  | missingPlacement (component : Id) (unit : Id)
  | missingComponent (component : Id)
  | duplicateObservation (component : Id) (unit : Id)
  | conflictingObservation (component : Id) (unit : Id)
  | missingObservationSource (component : Id) (unit : Id)
  | missingObservationTimestamp (component : Id) (unit : Id)
  | futureObservation (component : Id) (unit : Id) (collectedAt : Nat)
  | staleObservation (component : Id) (unit : Id) (age : Nat) (maxAge : Nat)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Expected deployed version for a component, falling back to the model version. -/
def expectedArtifactVersion (A : Architecture) (component : Id) : Nat :=
  match A.componentArtifacts.find? (fun a => a.component == component) with
  | some a => a.version
  | none => A.modelVersion

/-- Expected artifact digest for a component, if declared. -/
def expectedArtifactDigest (A : Architecture) (component : Id) : Option String :=
  match A.componentArtifacts.find? (fun a => a.component == component) with
  | some a => a.digest
  | none => none

/-- Declared environment for a deployment unit, if any. -/
def declaredEnvironmentOfUnit (A : Architecture) (unit : Id) : Option Id :=
  (A.environmentUnits.find? (fun e => e.unit == unit)).map EnvironmentUnit.environment

def observationPair (obs : RuntimeObservation) : Id × Id :=
  (obs.component, obs.unit)

def samePair (p : Id × Id) (obs : RuntimeObservation) : Bool :=
  p.1 == obs.component && p.2 == obs.unit

def observationPairHasConflict (observations : List RuntimeObservation)
    (pair : Id × Id) : Bool :=
  let matching := observations.filter (fun o => samePair pair o)
  (matching.map RuntimeObservation.artifactVersion).eraseDups.length > 1 ||
    (matching.map RuntimeObservation.digest).eraseDups.length > 1

def runtimeVersionIssues (A : Architecture) (obs : RuntimeObservation) :
    List RuntimeIssue :=
  let expectedVersion := expectedArtifactVersion A obs.component
  if obs.artifactVersion != expectedVersion then
    [.versionMismatch obs.component expectedVersion obs.artifactVersion]
  else []

def runtimeDigestIssues (A : Architecture) (obs : RuntimeObservation) :
    List RuntimeIssue :=
  match expectedArtifactDigest A obs.component with
  | none => []
  | some expected =>
      match obs.digest with
      | some actual =>
          if expected == actual then []
          else [.digestMismatch obs.component expected actual]
      | none => [.digestMismatch obs.component expected ""]

def runtimeEnvironmentIssues (A : Architecture) (obs : RuntimeObservation) :
    List RuntimeIssue :=
  match obs.environment, declaredEnvironmentOfUnit A obs.unit with
  | some actual, some expected =>
      if actual == expected then []
      else [.environmentMismatch obs.component obs.unit expected actual]
  | _, _ => []

def runtimeStructuralIssues (A : Architecture) (obs : RuntimeObservation) :
    List RuntimeIssue :=
  if !(A.components.contains obs.component) then
    [.unknownComponent obs.component]
  else if !(A.deploymentUnits.contains obs.unit) then
    [.unknownUnit obs.unit]
  else if !(A.placements.any (fun p =>
      p.component == obs.component && p.unit == obs.unit)) then
    [.unplacedObservation obs.component obs.unit]
  else
    runtimeVersionIssues A obs ++ runtimeDigestIssues A obs ++
      runtimeEnvironmentIssues A obs

def runtimeSourceIssues (obs : RuntimeObservation) : List RuntimeIssue :=
  match obs.source with
  | some _ => []
  | none => [.missingObservationSource obs.component obs.unit]

def runtimeTimestampIssues (now maxAge : Nat) (obs : RuntimeObservation) :
    List RuntimeIssue :=
  match obs.collectedAt with
  | none => [.missingObservationTimestamp obs.component obs.unit]
  | some t =>
      if t > now then [.futureObservation obs.component obs.unit t]
      else if now > t + maxAge then
        [.staleObservation obs.component obs.unit (now - t) maxAge]
      else []

def runtimeProvenanceIssues (now maxAge : Nat)
    (requireProvenance : Bool) (obs : RuntimeObservation) : List RuntimeIssue :=
  if !requireProvenance then []
  else runtimeSourceIssues obs ++ runtimeTimestampIssues now maxAge obs

def runtimeIssueForObservation (A : Architecture) (now maxAge : Nat)
    (requireProvenance : Bool) (obs : RuntimeObservation) : List RuntimeIssue :=
  runtimeStructuralIssues A obs ++
    runtimeProvenanceIssues now maxAge requireProvenance obs

/-- Per-observation issues for all runtime observations. -/
def runtimeObservationIssues (A : Architecture) (now maxAge : Nat)
    (requireProvenance : Bool) (observations : List RuntimeObservation) :
    List RuntimeIssue :=
  observations.flatMap (runtimeIssueForObservation A now maxAge requireProvenance)

/-- One duplicate issue for each repeated observation pair. -/
def runtimeDuplicateIssues (observations : List RuntimeObservation) :
    List RuntimeIssue :=
  let pairs := (observations.map observationPair).eraseDups
  pairs.filterMap (fun p =>
    if observations.countP (samePair p) > 1 then
      some (.duplicateObservation p.1 p.2)
    else none)

/-- One conflict issue for each repeated pair with differing versions or digests. -/
def runtimeConflictIssues (observations : List RuntimeObservation) :
    List RuntimeIssue :=
  let pairs := (observations.map observationPair).eraseDups
  pairs.filterMap (fun p =>
    if observations.countP (samePair p) > 1 &&
        observationPairHasConflict observations p then
      some (.conflictingObservation p.1 p.2)
    else none)

/-- One missing-placement issue for each declared placement without observations. -/
def runtimeMissingPlacementIssues (A : Architecture)
    (observations : List RuntimeObservation) : List RuntimeIssue :=
  let expectedPlacements := A.placements.eraseDups
  expectedPlacements.filterMap (fun p =>
    if observations.any (samePair (p.component, p.unit)) then none
    else some (.missingPlacement p.component p.unit))

/-- One missing-component issue for each unobserved, unplaced component. -/
def runtimeMissingComponentIssues (A : Architecture)
    (observations : List RuntimeObservation) : List RuntimeIssue :=
  let placedComponents := (A.placements.map Placement.component).eraseDups
  let missingComponents :=
    A.components.filter (fun c =>
      !(observations.any (fun o => o.component == c)) &&
        !(placedComponents.contains c))
  missingComponents.map RuntimeIssue.missingComponent

/-- Rich reconciliation issues with placement coverage, duplicate/conflict
detection, optional provenance/freshness checks, and per-component versions. -/
def runtimeIssuesFor (A : Architecture) (now maxAge : Nat)
    (requireProvenance : Bool) (observations : List RuntimeObservation) :
    List RuntimeIssue :=
  runtimeObservationIssues A now maxAge requireProvenance observations ++
    runtimeDuplicateIssues observations ++
    runtimeConflictIssues observations ++
    runtimeMissingPlacementIssues A observations ++
    runtimeMissingComponentIssues A observations

/-- Compatibility entry point: reconciliation without freshness enforcement. -/
def runtimeIssues (A : Architecture)
    (observations : List RuntimeObservation) : List RuntimeIssue :=
  runtimeIssuesFor A A.asOf 0 false observations

/-- Reconciliation report that includes the selected policy gate. `clean` means
the architecture passes the gate and no runtime issue was found. -/
structure RuntimeReconciliationReport where
  profile : PolicyProfile
  architectureValid : Bool
  gateAccepted : Bool
  policyViolations : List PolicyViolation
  issues : List RuntimeIssue
  clean : Bool
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

def runtimeReconciliationReportWith (P : PolicyProfile) (now maxAge : Nat)
    (requireProvenance : Bool) (A : Architecture)
    (observations : List RuntimeObservation) : RuntimeReconciliationReport :=
  let gate := gateReport P A
  let issues := runtimeIssuesFor A now maxAge requireProvenance observations
  { profile := P
    architectureValid := gate.architectureValid
    gateAccepted := gate.accepted
    policyViolations := gate.policyViolations
    issues := issues
    clean := gate.accepted && issues.isEmpty }

def runtimeReconciliationReport (P : PolicyProfile) (A : Architecture)
    (observations : List RuntimeObservation) : RuntimeReconciliationReport :=
  runtimeReconciliationReportWith P A.asOf 0 false A observations

namespace Examples.Runtime

open Architecture

/-- Matching observations for both governed components and declared version. -/
theorem runtime_clean :
    runtimeIssues Architecture.Examples.Governance.governedArchitecture
      [⟨"web", "prod-cluster", 1, none, none, none, none⟩
      , ⟨"orders", "prod-cluster", 1, none, none, none, none⟩] = [] := by
  decide

theorem runtime_unknown_component :
    runtimeIssues Architecture.Examples.Governance.governedArchitecture
      [⟨"ghost", "prod-cluster", 1, none, none, none, none⟩
      , ⟨"web", "prod-cluster", 1, none, none, none, none⟩
      , ⟨"orders", "prod-cluster", 1, none, none, none, none⟩] =
      [.unknownComponent "ghost"] := by
  decide

theorem runtime_unknown_unit :
    runtimeIssues Architecture.Examples.Governance.governedArchitecture
      [⟨"web", "qa-cluster", 1, none, none, none, none⟩
      , ⟨"orders", "prod-cluster", 1, none, none, none, none⟩] =
      [.unknownUnit "qa-cluster", .missingPlacement "web" "prod-cluster"] := by
  decide

/-- `staging` is a declared unit but has no placement for `web`. -/
def stagedArchitecture : Architecture :=
  { Architecture.Examples.Governance.governedArchitecture with
    deploymentUnits := ["prod-cluster", "staging"] }

theorem runtime_unplaced_observation :
    runtimeIssues stagedArchitecture
      [⟨"web", "staging", 1, none, none, none, none⟩
      , ⟨"orders", "prod-cluster", 1, none, none, none, none⟩] =
      [.unplacedObservation "web" "staging", .missingPlacement "web" "prod-cluster"] := by
  decide

theorem runtime_version_mismatch :
    runtimeIssues Architecture.Examples.Governance.governedArchitecture
      [⟨"web", "prod-cluster", 2, none, none, none, none⟩
      , ⟨"orders", "prod-cluster", 1, none, none, none, none⟩] =
      [.versionMismatch "web" 1 2] := by
  decide

theorem runtime_missing_component :
    runtimeIssues Architecture.Examples.Governance.governedArchitecture
      [⟨"web", "prod-cluster", 1, none, none, none, none⟩] =
      [.missingPlacement "orders" "prod-cluster"] := by
  decide

theorem runtime_issue_ordering :
    runtimeIssues Architecture.Examples.Governance.governedArchitecture
      [⟨"web", "prod-cluster", 2, none, none, none, none⟩] =
      [.versionMismatch "web" 1 2, .missingPlacement "orders" "prod-cluster"] := by
  decide

/-- Provenance and freshness checks are opt-in. -/
theorem runtime_stale_observation_reported :
    runtimeIssuesFor Architecture.Examples.Governance.governedArchitecture
        100 10 true
        [⟨"web", "prod-cluster", 1, none, some 50, some "collector", none⟩
        , ⟨"orders", "prod-cluster", 1, none, some 95, some "collector", none⟩] =
      [.staleObservation "web" "prod-cluster" 50 10] := by
  decide

end Examples.Runtime

end Architecture
