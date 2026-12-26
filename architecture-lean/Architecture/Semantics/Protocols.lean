import Std
import Lean.Data.Json
import Architecture.Kernel.Axioms
import Architecture.Semantics.Security
import Architecture.Kernel.Witness

namespace Architecture

open Lean

/-! ## Behavioral protocols: delivery semantics and sync deadlock freedom

Three families of violations:

* `nonIdempotentAtLeastOnce`: a connector protocol demands at-least-once
  delivery without idempotency on an asynchronous connector, so retries may
  apply a message more than once.
* `invalidCompensationDirection`: a saga compensator does not reverse the
  endpoints of its connector (the compensator must be called by the original
  server and call back on the original client).
* `syncDeadlockCycle`: a declared component lies on a cycle of synchronous
  connectors, so a request may wait forever on itself. -/

/-- A behavioral protocol violation. -/
inductive ProtocolViolation where
  | nonIdempotentAtLeastOnce (connector : Id)
  | invalidCompensationDirection (connector : Id) (compensator : Id)
  | syncDeadlockCycle (component : Id)
deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- The connector with id `cid`, resolved through `A.connectors`. -/
def connectorById (A : Architecture) (cid : Id) : Option Connector :=
  A.connectors.find? (fun k => k.id == cid)

/-- True when protocol `cp` demands at-least-once delivery without
idempotency and its connector resolves and is asynchronous. -/
def nonIdempotentAsync (A : Architecture) (cp : ConnectorProtocol) : Bool :=
  cp.delivery == .atLeastOnce && !cp.idempotent &&
    match connectorById A cp.connector with
    | some k => k.mode == .async
    | none => false

/-- The violation emitted for protocol `cp` when it demands at-least-once
delivery without idempotency on an asynchronous connector. -/
def nonIdempotentViolationOf (A : Architecture) (cp : ConnectorProtocol) :
    Option ProtocolViolation :=
  if nonIdempotentAsync A cp then
    some (ProtocolViolation.nonIdempotentAtLeastOnce cp.connector)
  else none

/-- Connector protocols that require at-least-once delivery without
idempotency on asynchronous connectors. -/
def nonIdempotentAtLeastOnceViolations (A : Architecture) : List ProtocolViolation :=
  A.connectorProtocols.filterMap (nonIdempotentViolationOf A)

/-- Saga compensation reverses the endpoints of connector `k`: the
compensator is called by the original server (`c2 == s1`) and calls back on
the original client (`s2 == c1`). -/
def compensationReversesEndpoints (A : Architecture) (k comp : Connector) : Bool :=
  match connectorClientComponent A k, connectorServerComponent A k,
      connectorClientComponent A comp, connectorServerComponent A comp with
  | some c1, some s1, some c2, some s2 => c2 == s1 && s2 == c1
  | _, _, _, _ => false

/-- The `(connector, compensator)` pair flagged when protocol `cp` declares a
compensating connector whose endpoints do not reverse the endpoints of the
connector. -/
def invalidCompensationPair (A : Architecture) (cp : ConnectorProtocol) :
    Option (Id × Id) :=
  match cp.compensatingConnector, connectorById A cp.connector with
  | some compId, some k =>
      match connectorById A compId with
      | some comp =>
          if compensationReversesEndpoints A k comp then none
          else some (cp.connector, compId)
      | none => none
  | _, _ => none

/-- The violation emitted for protocol `cp` when its declared saga
compensator does not reverse the endpoints of the connector. -/
def invalidCompensationViolationOf (A : Architecture) (cp : ConnectorProtocol) :
    Option ProtocolViolation :=
  (invalidCompensationPair A cp).map
    (fun p => ProtocolViolation.invalidCompensationDirection p.1 p.2)

/-- Connector protocols whose declared saga compensator does not reverse the
endpoints of the connector. -/
def invalidCompensationViolations (A : Architecture) : List ProtocolViolation :=
  A.connectorProtocols.filterMap (invalidCompensationViolationOf A)

/-- The server component of the synchronous connector `k`, when `k` is
synchronous and its client component is `u`. -/
def syncCallTargetOf (A : Architecture) (u : Id) (k : Connector) : Option Id :=
  if connectorClientComponent A k == some u then
    connectorServerComponent A k
  else none

/-- One-step expansion of a synchronous frontier: the server components of
all synchronous connectors called by `u`. -/
def syncCallTargets (A : Architecture) (u : Id) : List Id :=
  (A.connectors.filter (fun k => k.mode == .sync)).filterMap (syncCallTargetOf A u)

/-- One-step expansion of a synchronous frontier: all distinct synchronous
call targets of the frontier components. -/
def expandSync (A : Architecture) (frontier : List Id) : List Id :=
  (frontier.flatMap (syncCallTargets A)).eraseDups

/-- Components reachable from `frontier` within at most `n` synchronous
expansion steps, including the frontier itself. -/
def syncReachableWithin (A : Architecture) : Nat → List Id → List Id
  | 0, frontier => frontier.eraseDups
  | n + 1, frontier =>
      (frontier.eraseDups ++ syncReachableWithin A n (expandSync A frontier)).eraseDups

/-- True when `c` is reached again after at least one synchronous call step,
starting from its one-step synchronous successors and expanding at most
`A.components.length + 1` times. -/
def hasSyncCycleFrom (A : Architecture) (c : Id) : Bool :=
  (syncReachableWithin A (A.components.length + 1) (expandSync A [c])).contains c

/-- Declared components lying on a synchronous call cycle. -/
def syncDeadlockComponents (A : Architecture) : List Id :=
  A.components.filter (hasSyncCycleFrom A)

/-- Protocol policy: idempotent at-least-once delivery, endpoint-reversing
saga compensators, and no synchronous call cycles. -/
def protocolViolations (A : Architecture) : List ProtocolViolation :=
  nonIdempotentAtLeastOnceViolations A ++ invalidCompensationViolations A ++
    (syncDeadlockComponents A).map ProtocolViolation.syncDeadlockCycle

/-- `protocolViolations A` is empty. -/
def protocolsOk (A : Architecture) : Bool := protocolViolations A == []

namespace Examples.Protocols

open Architecture

/-- Ports for the protocol examples: `web` calls `orders`, `orders` sends
events to `payments`, and `payments` compensates by calling back to
`orders`. -/
def protocolPorts : List Port :=
  [ ⟨"web.orders.req", "web", .required⟩
  , ⟨"orders.api.prov", "orders", .provided⟩
  , ⟨"orders.pay.req", "orders", .required⟩
  , ⟨"payments.api.prov", "payments", .provided⟩
  , ⟨"payments.comp.req", "payments", .required⟩
  , ⟨"orders.comp.prov", "orders", .provided⟩ ]

/-- Connectors for the protocol examples: one synchronous call, one
asynchronous event flow, and one endpoint-reversing compensator. -/
def protocolConnectors : List Connector :=
  [ ⟨"web-to-orders", "web.orders.req", "orders.api.prov", .sync⟩
  , ⟨"orders-to-payments", "orders.pay.req", "payments.api.prov", .async⟩
  , ⟨"payments-to-orders", "payments.comp.req", "orders.comp.prov", .sync⟩ ]

/-- A protocol-clean architecture: `web` calls `orders` synchronously,
`orders` publishes idempotent at-least-once events to `payments`, and the
saga compensator reverses the endpoints. -/
def validProtocolsArchitecture : Architecture :=
  { baseArchitecture with
    components := ["web", "orders", "payments"]
    ports := protocolPorts
    connectors := protocolConnectors
    connectorProtocols :=
      [ ⟨"web-to-orders", .atMostOnce, true, true, none⟩
      , ⟨"orders-to-payments", .atLeastOnce, true, false, some "payments-to-orders"⟩ ] }

theorem valid_connectorById :
    connectorById validProtocolsArchitecture "orders-to-payments" =
      some ⟨"orders-to-payments", "orders.pay.req", "payments.api.prov", .async⟩ := by
  decide

theorem valid_compensationReverses :
    compensationReversesEndpoints validProtocolsArchitecture
      ⟨"orders-to-payments", "orders.pay.req", "payments.api.prov", .async⟩
      ⟨"payments-to-orders", "payments.comp.req", "orders.comp.prov", .sync⟩ = true := by
  decide

theorem valid_nonIdempotentAtLeastOnceViolations_nil :
    nonIdempotentAtLeastOnceViolations validProtocolsArchitecture = [] := by
  decide

theorem valid_invalidCompensationViolations_nil :
    invalidCompensationViolations validProtocolsArchitecture = [] := by
  decide

theorem valid_syncDeadlockComponents_nil :
    syncDeadlockComponents validProtocolsArchitecture = [] := by
  decide

theorem valid_protocolViolations_nil :
    protocolViolations validProtocolsArchitecture = [] := by
  decide

theorem valid_protocolsOk :
    protocolsOk validProtocolsArchitecture = true := by
  decide

/-- Variant: the at-least-once event protocol is no longer idempotent, so
retries may apply a payment event more than once. -/
def nonIdempotentArchitecture : Architecture :=
  { validProtocolsArchitecture with
    connectorProtocols :=
      [ ⟨"web-to-orders", .atMostOnce, true, true, none⟩
      , ⟨"orders-to-payments", .atLeastOnce, false, false, some "payments-to-orders"⟩ ] }

theorem nonIdempotent_protocolViolations_eq :
    protocolViolations nonIdempotentArchitecture =
      [ProtocolViolation.nonIdempotentAtLeastOnce "orders-to-payments"] := by
  decide

theorem nonIdempotent_violation_mem :
    ProtocolViolation.nonIdempotentAtLeastOnce "orders-to-payments" ∈
      protocolViolations nonIdempotentArchitecture := by
  decide

theorem nonIdempotent_protocolsOk_false :
    protocolsOk nonIdempotentArchitecture = false := by
  decide

/-- Variant: the saga compensator points at `web-to-orders`, which does not
reverse the endpoints of `orders-to-payments`. -/
def wrongCompensatorArchitecture : Architecture :=
  { validProtocolsArchitecture with
    connectorProtocols :=
      [ ⟨"web-to-orders", .atMostOnce, true, true, none⟩
      , ⟨"orders-to-payments", .atLeastOnce, true, false, some "web-to-orders"⟩ ] }

theorem wrongCompensator_protocolViolations_eq :
    protocolViolations wrongCompensatorArchitecture =
      [ProtocolViolation.invalidCompensationDirection
        "orders-to-payments" "web-to-orders"] := by
  decide

theorem wrongCompensator_violation_mem :
    ProtocolViolation.invalidCompensationDirection "orders-to-payments"
      "web-to-orders" ∈ protocolViolations wrongCompensatorArchitecture := by
  decide

theorem wrongCompensator_protocolsOk_false :
    protocolsOk wrongCompensatorArchitecture = false := by
  decide

/-- Variant: `orders` calls back to `web` synchronously, so `web` and
`orders` sit on a synchronous call cycle and a request may deadlock. -/
def syncCycleArchitecture : Architecture :=
  { validProtocolsArchitecture with
    ports :=
      protocolPorts ++
        [ ⟨"orders.web.req", "orders", .required⟩
        , ⟨"web.api.prov", "web", .provided⟩ ]
    connectors :=
      protocolConnectors ++
        [ ⟨"orders-to-web", "orders.web.req", "web.api.prov", .sync⟩ ] }

theorem syncCycle_syncDeadlockComponents_eq :
    syncDeadlockComponents syncCycleArchitecture = ["web", "orders"] := by
  decide

theorem syncCycle_web_mem :
    ProtocolViolation.syncDeadlockCycle "web" ∈
      protocolViolations syncCycleArchitecture := by
  decide

theorem syncCycle_orders_mem :
    ProtocolViolation.syncDeadlockCycle "orders" ∈
      protocolViolations syncCycleArchitecture := by
  decide

theorem syncCycle_protocolViolations_eq :
    protocolViolations syncCycleArchitecture =
      [ ProtocolViolation.syncDeadlockCycle "web"
      , ProtocolViolation.syncDeadlockCycle "orders" ] := by
  decide

theorem syncCycle_protocolsOk_false :
    protocolsOk syncCycleArchitecture = false := by
  decide

end Examples.Protocols

end Architecture
