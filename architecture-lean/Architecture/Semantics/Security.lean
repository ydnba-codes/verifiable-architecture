import Std
import Lean.Data.Json
import Architecture.Kernel.Axioms
import Architecture.Semantics.Validation
import Architecture.Kernel.Witness

namespace Architecture

open Lean

/-- Clearance assigned to component `c`, using the first matching entry. -/
def clearanceFor (A : Architecture) (c : Id) : Option DataClassification :=
  (A.componentClearances.find? (fun x => x.component == c)).map
    ComponentClearance.clearance

/-- Classification assigned to store `s`, using the first matching entry. -/
def classificationForStore (A : Architecture) (s : Id) : Option DataClassification :=
  (A.dataClassifications.find? (fun x => x.store == s)).map
    StoreClassification.classification

/-- Trust zone assigned to component `c`, using the first matching entry. -/
def zoneOfComponent (A : Architecture) (c : Id) : Option Id :=
  (A.componentZones.find? (fun x => x.component == c)).map ComponentZone.zone

/-- A data-access violation: `component` holds clearance `held` but accesses
`store` requiring `required`, with `held.rank < required.rank`. -/
structure DataAccessViolation where
  component : Id
  store : Id
  held : DataClassification
  required : DataClassification
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Violation for a single `(component, store)` access, if both the component
clearance and store classification are declared and the clearance is lower. -/
def dataAccessViolationFor (A : Architecture) (component store : Id) :
    Option DataAccessViolation :=
  match clearanceFor A component, classificationForStore A store with
  | some held, some required =>
      if held.rank < required.rank then
        some ⟨component, store, held, required⟩
      else none
  | _, _ => none

/-- All data-access violations: writes first, then reads, in declaration order. -/
def dataAccessViolations (A : Architecture) : List DataAccessViolation :=
  (A.writes.filterMap (fun w => dataAccessViolationFor A w.writer w.store)) ++
  (A.reads.filterMap (fun r => dataAccessViolationFor A r.reader r.store))

/-- Component owning port `port`, resolved through `A.ports`. -/
def portOwnerComponent (A : Architecture) (port : Id) : Option Id :=
  (A.ports.find? (fun p => p.id == port)).map Port.owner

/-- Component owning the client endpoint port of connector `k`. -/
def connectorClientComponent (A : Architecture) (k : Connector) : Option Id :=
  portOwnerComponent A k.client

/-- Component owning the server endpoint port of connector `k`. -/
def connectorServerComponent (A : Architecture) (k : Connector) : Option Id :=
  portOwnerComponent A k.server

/-- The component owning a connector, resolved via its client endpoint port. -/
def connectorOwner (A : Architecture) (k : Connector) : Option Id :=
  connectorClientComponent A k

/-- A connector is cross-zone when both endpoint components have declared,
distinct trust zones. -/
def connectorIsCrossZone (A : Architecture) (k : Connector) : Bool :=
  match connectorClientComponent A k, connectorServerComponent A k with
  | some client, some server =>
      match zoneOfComponent A client, zoneOfComponent A server with
      | some clientZone, some serverZone => clientZone != serverZone
      | _, _ => false
  | _, _ => false

/-- True when connector `connector` has an approved, unexpired gateway with a
declared principal as approver. -/
def gatewayApproved (A : Architecture) (connector : Id) : Bool :=
  A.zoneGateways.any (fun g =>
    g.connector == connector && g.approved &&
      match g.approver, g.expiresAt with
      | some approver, some expiry =>
          A.principals.any (fun p => p.id == approver) && A.asOf <= expiry
      | _, _ => false)

/-- Trust level of the zone assigned to component `c`, if declared. -/
def trustLevelOfComponent (A : Architecture) (c : Id) : Option Nat :=
  match zoneOfComponent A c with
  | none => none
  | some z => (A.trustZones.find? (fun t => t.id == z)).map TrustZone.trustLevel

/-- A cross-zone connector may not move from a higher-trust zone to a
lower-trust zone, even with an otherwise approved gateway. -/
def connectorTrustDowngrade (A : Architecture) (k : Connector) : Bool :=
  match connectorClientComponent A k, connectorServerComponent A k with
  | some client, some server =>
      match trustLevelOfComponent A client, trustLevelOfComponent A server with
      | some clientTrust, some serverTrust => clientTrust > serverTrust
      | _, _ => false
  | _, _ => false

/-- IDs of cross-zone connectors lacking an approved gateway or moving from a
higher-trust zone to a lower-trust zone. -/
def unauthorizedCrossZoneConnectors (A : Architecture) : List Id :=
  (A.connectors.filter (fun k =>
    connectorIsCrossZone A k &&
      (!gatewayApproved A k.id || connectorTrustDowngrade A k))).map Connector.id

/-- Security policy: no data-access violations and no unauthorized cross-zone
connectors. -/
def securityPolicyOk (A : Architecture) : Bool :=
  dataAccessViolations A == [] && unauthorizedCrossZoneConnectors A == []

namespace Examples.Security

open Architecture

/-- The base connector from `web` to `orders`. -/
def webToOrdersConnector : Connector :=
  ⟨"web-to-orders", "web.orders.req", "orders.api.prov", .sync⟩

/-- A security extension of `baseArchitecture`: `web` is in the low-trust
`edge` zone, `orders` is in the high-trust `core` zone, the cross-zone
connector has an approved gateway, `orders.db` is confidential, and each
component holds appropriate clearance. -/
def compliantSecurityArchitecture : Architecture :=
  { baseArchitecture with
    trustZones :=
      [ ⟨"edge", 0⟩
      , ⟨"core", 2⟩ ]
    componentZones :=
      [ ⟨"web", "edge"⟩
      , ⟨"orders", "core"⟩ ]
    zoneGateways := [⟨"web-to-orders", true, some "team-compliance", some 200⟩]
    dataClassifications := [⟨"orders.db", .confidentialData⟩]
    componentClearances :=
      [ ⟨"web", .publicData⟩
      , ⟨"orders", .confidentialData⟩ ] }

theorem compliant_connectorOwner :
    connectorOwner compliantSecurityArchitecture webToOrdersConnector =
      some "web" := by
  decide

theorem compliant_connectorIsCrossZone :
    connectorIsCrossZone compliantSecurityArchitecture webToOrdersConnector =
      true := by
  decide

theorem compliant_dataAccessViolations_nil :
    dataAccessViolations compliantSecurityArchitecture = [] := by
  decide

theorem compliant_unauthorizedCrossZoneConnectors_nil :
    unauthorizedCrossZoneConnectors compliantSecurityArchitecture = [] := by
  decide

theorem compliant_securityPolicyOk :
    securityPolicyOk compliantSecurityArchitecture = true := by
  decide

/-- Variant: no zone gateway is declared for the cross-zone connector. -/
def ungatedSecurityArchitecture : Architecture :=
  { compliantSecurityArchitecture with
    zoneGateways := [] }

theorem ungated_unauthorized_eq :
    unauthorizedCrossZoneConnectors ungatedSecurityArchitecture =
      ["web-to-orders"] := by
  decide

theorem ungated_securityPolicyOk_false :
    securityPolicyOk ungatedSecurityArchitecture = false := by
  decide

/-- Variant: the zone gateway for the cross-zone connector is not approved. -/
def unapprovedGatewayArchitecture : Architecture :=
  { compliantSecurityArchitecture with
    zoneGateways := [⟨"web-to-orders", false, some "team-compliance", some 200⟩] }

theorem unapprovedGateway_unauthorized_eq :
    unauthorizedCrossZoneConnectors unapprovedGatewayArchitecture =
      ["web-to-orders"] := by
  decide

theorem unapprovedGateway_securityPolicyOk_false :
    securityPolicyOk unapprovedGatewayArchitecture = false := by
  decide

/-- Variant: `web` reads the confidential `orders.db` while holding only
public clearance. -/
def webReadsOrdersArchitecture : Architecture :=
  { compliantSecurityArchitecture with
    reads := compliantSecurityArchitecture.reads ++ [⟨"web", "orders.db"⟩] }

theorem webReadsOrders_dataAccessViolations_eq :
    dataAccessViolations webReadsOrdersArchitecture =
      [⟨"web", "orders.db", .publicData, .confidentialData⟩] := by
  decide

theorem webReadsOrders_violation_mem :
    DataAccessViolation.mk "web" "orders.db" .publicData .confidentialData ∈
      dataAccessViolations webReadsOrdersArchitecture := by
  decide

theorem webReadsOrders_dataAccessViolations_nonempty :
    dataAccessViolations webReadsOrdersArchitecture ≠ [] := by
  decide

theorem webReadsOrders_securityPolicyOk_false :
    securityPolicyOk webReadsOrdersArchitecture = false := by
  decide

/-- Variant: `orders` also has only public clearance, so its own write (and
read) of the confidential `orders.db` are violations as well. -/
def publicClearanceOrdersArchitecture : Architecture :=
  { webReadsOrdersArchitecture with
    componentClearances :=
      [ ⟨"web", .publicData⟩
      , ⟨"orders", .publicData⟩ ] }

theorem publicClearanceOrders_dataAccessViolations_eq :
    dataAccessViolations publicClearanceOrdersArchitecture =
      [ ⟨"orders", "orders.db", .publicData, .confidentialData⟩
      , ⟨"orders", "orders.db", .publicData, .confidentialData⟩
      , ⟨"web", "orders.db", .publicData, .confidentialData⟩ ] := by
  decide

theorem publicClearanceOrders_ownerWriteViolation_mem :
    DataAccessViolation.mk "orders" "orders.db" .publicData .confidentialData ∈
      dataAccessViolations publicClearanceOrdersArchitecture := by
  decide

theorem publicClearanceOrders_securityPolicyOk_false :
    securityPolicyOk publicClearanceOrdersArchitecture = false := by
  decide

end Examples.Security

end Architecture
