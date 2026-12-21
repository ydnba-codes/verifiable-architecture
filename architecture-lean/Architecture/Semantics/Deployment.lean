import Std
import Lean.Data.Json
import Architecture.Kernel.Axioms
import Architecture.Semantics.Validation
import Architecture.Kernel.Witness

namespace Architecture

open Lean

/-- Environment assigned to deployment unit `u`, using the first matching entry. -/
def environmentOfUnit (A : Architecture) (u : Id) : Option Id :=
  (A.environmentUnits.find? (fun e => e.unit == u)).map
    EnvironmentUnit.environment

/-- Failure domain assigned to deployment unit `u`, using the first matching entry. -/
def failureDomainOfUnit (A : Architecture) (u : Id) : Option Id :=
  (A.unitDomains.find? (fun d => d.unit == u)).map UnitDomain.domain

/-- All placements of component `c`, in declaration order. -/
def placementsOf (A : Architecture) (c : Id) : List Placement :=
  A.placements.filter (fun p => p.component == c)

/-- Distinct failure domains reached by component `c` through its placements.
Units without a declared failure domain are ignored. -/
def distinctDomainsOfComponent (A : Architecture) (c : Id) : List Id :=
  ((placementsOf A c).filterMap (fun p => failureDomainOfUnit A p.unit)).eraseDups

/-- Components whose replica policy asks for more than one replica and whose
component spans fewer distinct failure domains than `minReplicas`. -/
def replicaDeficits (A : Architecture) : List Id :=
  (A.replicaPolicies.filter (fun r =>
    r.minReplicas > 0 &&
      (distinctDomainsOfComponent A r.component).length < r.minReplicas)).map
    ComponentReplicaPolicy.component

/-- True when a failure domain is declared in `A.failureDomains`. -/
def failureDomainDeclared (A : Architecture) (d : Id) : Bool :=
  A.failureDomains.any (fun f => f.id == d)

/-- True when units `u1` and `u2` map to the same declared failure domain. -/
def unitsShareFailureDomain (A : Architecture) (u1 u2 : Id) : Bool :=
  match failureDomainOfUnit A u1, failureDomainOfUnit A u2 with
  | some d1, some d2 => d1 == d2 && failureDomainDeclared A d1
  | _, _ => false

/-- True when placements `p` and `q` violate separation kind `kind`. -/
def placementsViolateSeparation (A : Architecture) (kind : SeparationKind)
    (p q : Placement) : Bool :=
  match kind with
  | .differentUnits => p.unit == q.unit
  | .differentDomains =>
      p.unit == q.unit || unitsShareFailureDomain A p.unit q.unit

/-- True when requirement `r` is violated by some pair of placements of its
two components. Components with no placements produce no violation. -/
def separationViolated (A : Architecture) (r : SeparationRequirement) : Bool :=
  let firstPlacements := placementsOf A r.first
  let secondPlacements := placementsOf A r.second
  firstPlacements.any (fun p =>
    secondPlacements.any (fun q => placementsViolateSeparation A r.kind p q))

/-- Separation requirements violated by the current placements. -/
def separationViolations (A : Architecture) : List SeparationRequirement :=
  A.separationRequirements.filter (fun r => separationViolated A r)

/-- Declared deployment units with no assigned environment. -/
def unitsMissingEnvironment (A : Architecture) : List Id :=
  A.deploymentUnits.filter (fun u =>
    !(A.environmentUnits.any (fun e => e.unit == u)))

/-- Declared deployment units with no assigned failure domain. -/
def unitsMissingFailureDomain (A : Architecture) : List Id :=
  A.deploymentUnits.filter (fun u =>
    !(A.unitDomains.any (fun d => d.unit == u)))

/-- Production environments with no unit that has a declared failure domain. -/
def productionEnvironmentIssues (A : Architecture) : List Id :=
  (A.environments.filter (fun e =>
    e.kind == .production &&
      !(A.environmentUnits.any (fun eu =>
        eu.environment == e.id &&
          A.unitDomains.any (fun ud => ud.unit == eu.unit))))).map Environment.id

/-- Deployment policy: no replica deficits and no separation violations.
Environment and failure-domain coverage are exposed separately by
`unitsMissingEnvironment` and `unitsMissingFailureDomain`. -/
def deploymentPolicyOk (A : Architecture) : Bool :=
  replicaDeficits A == [] && separationViolations A == []

namespace Examples.Deployment

open Architecture

/-- A resilient deployment extending `baseArchitecture`: `orders` is placed in
two production units in separate failure domains, `web` is placed in a third
production unit with its own failure domain, and `orders` requires two
replicas spanning distinct domains. -/
def resilientDeploymentArchitecture : Architecture :=
  { baseArchitecture with
    deploymentUnits := ["prod-a", "prod-b", "prod-edge"]
    environments := [⟨"prod", .production⟩]
    environmentUnits :=
      [ ⟨"prod-a", "prod"⟩
      , ⟨"prod-b", "prod"⟩
      , ⟨"prod-edge", "prod"⟩ ]
    failureDomains :=
      [ ⟨"zone-a", .zone⟩
      , ⟨"zone-b", .zone⟩
      , ⟨"zone-edge", .zone⟩ ]
    unitDomains :=
      [ ⟨"prod-a", "zone-a"⟩
      , ⟨"prod-b", "zone-b"⟩
      , ⟨"prod-edge", "zone-edge"⟩ ]
    placements :=
      [ ⟨"web", "prod-edge"⟩
      , ⟨"orders", "prod-a"⟩
      , ⟨"orders", "prod-b"⟩ ]
    replicaPolicies := [⟨"orders", 2⟩]
    separationRequirements := [⟨"web", "orders", .differentDomains⟩] }

theorem resilient_distinctDomains_orders :
    distinctDomainsOfComponent resilientDeploymentArchitecture "orders" =
      ["zone-a", "zone-b"] := by
  decide

theorem resilient_replicaDeficits_nil :
    replicaDeficits resilientDeploymentArchitecture = [] := by
  decide

theorem resilient_separationViolations_nil :
    separationViolations resilientDeploymentArchitecture = [] := by
  decide

theorem resilient_deploymentPolicyOk :
    deploymentPolicyOk resilientDeploymentArchitecture = true := by
  decide

theorem resilient_unitsMissingEnvironment_nil :
    unitsMissingEnvironment resilientDeploymentArchitecture = [] := by
  decide

theorem resilient_unitsMissingFailureDomain_nil :
    unitsMissingFailureDomain resilientDeploymentArchitecture = [] := by
  decide

/-- Variant: `orders` is placed only in `prod-a`, so it spans a single failure
domain and misses its two-replica requirement. -/
def singleDomainOrdersArchitecture : Architecture :=
  { resilientDeploymentArchitecture with
    placements :=
      [ ⟨"web", "prod-edge"⟩
      , ⟨"orders", "prod-a"⟩ ] }

theorem singleDomain_orders_deficit_mem :
    "orders" ∈ replicaDeficits singleDomainOrdersArchitecture := by
  decide

theorem singleDomain_replicaDeficits_eq :
    replicaDeficits singleDomainOrdersArchitecture = ["orders"] := by
  decide

/-- Variant: both components are placed only in `prod-a`, violating the
different-domains separation requirement by sharing a unit. -/
def coLocatedInOneUnitArchitecture : Architecture :=
  { resilientDeploymentArchitecture with
    placements :=
      [ ⟨"web", "prod-a"⟩
      , ⟨"orders", "prod-a"⟩ ] }

theorem coLocatedUnit_separationViolations_nonempty :
    separationViolations coLocatedInOneUnitArchitecture ≠ [] := by
  decide

theorem coLocatedUnit_separationViolation_mem :
    SeparationRequirement.mk "web" "orders" .differentDomains ∈
      separationViolations coLocatedInOneUnitArchitecture := by
  decide

theorem coLocatedUnit_deploymentPolicyOk_false :
    deploymentPolicyOk coLocatedInOneUnitArchitecture = false := by
  decide

/-- Variant: `web` is in `prod-a` and `orders` is in `prod-b`, so they share
no unit, but both units are mapped to `zone-a`, violating different-domains
separation. -/
def sameFailureDomainArchitecture : Architecture :=
  { resilientDeploymentArchitecture with
    unitDomains :=
      [ ⟨"prod-a", "zone-a"⟩
      , ⟨"prod-b", "zone-a"⟩
      , ⟨"prod-edge", "zone-edge"⟩ ]
    placements :=
      [ ⟨"web", "prod-a"⟩
      , ⟨"orders", "prod-b"⟩ ] }

theorem sameDomain_separationViolations_nonempty :
    separationViolations sameFailureDomainArchitecture ≠ [] := by
  decide

theorem sameDomain_separationViolation_mem :
    SeparationRequirement.mk "web" "orders" .differentDomains ∈
      separationViolations sameFailureDomainArchitecture := by
  decide

theorem sameDomain_deploymentPolicyOk_false :
    deploymentPolicyOk sameFailureDomainArchitecture = false := by
  decide

/-- Variant: a declared deployment unit without an environment entry appears in
`unitsMissingEnvironment`. -/
def unitMissingEnvironmentArchitecture : Architecture :=
  { resilientDeploymentArchitecture with
    deploymentUnits := ["prod-a", "prod-b", "prod-edge", "prod-c"]
    unitDomains :=
      [ ⟨"prod-a", "zone-a"⟩
      , ⟨"prod-b", "zone-b"⟩
      , ⟨"prod-edge", "zone-edge"⟩
      , ⟨"prod-c", "zone-a"⟩ ] }

theorem unitMissingEnvironment_prod_c_mem :
    "prod-c" ∈ unitsMissingEnvironment unitMissingEnvironmentArchitecture := by
  decide

theorem unitMissingEnvironment_eq :
    unitsMissingEnvironment unitMissingEnvironmentArchitecture = ["prod-c"] := by
  decide

theorem unitMissingEnvironment_failureDomains_nil :
    unitsMissingFailureDomain unitMissingEnvironmentArchitecture = [] := by
  decide

/-- Variant: a declared deployment unit without a failure-domain entry appears
in `unitsMissingFailureDomain`. -/
def unitMissingFailureDomainArchitecture : Architecture :=
  { resilientDeploymentArchitecture with
    deploymentUnits := ["prod-a", "prod-b", "prod-edge", "prod-c"]
    environmentUnits :=
      [ ⟨"prod-a", "prod"⟩
      , ⟨"prod-b", "prod"⟩
      , ⟨"prod-edge", "prod"⟩
      , ⟨"prod-c", "prod"⟩ ] }

theorem unitMissingFailureDomain_prod_c_mem :
    "prod-c" ∈ unitsMissingFailureDomain unitMissingFailureDomainArchitecture := by
  decide

theorem unitMissingFailureDomain_eq :
    unitsMissingFailureDomain unitMissingFailureDomainArchitecture = ["prod-c"] := by
  decide

theorem unitMissingFailureDomain_environments_nil :
    unitsMissingEnvironment unitMissingFailureDomainArchitecture = [] := by
  decide

end Examples.Deployment

end Architecture
