import Std
import Lean.Data.Json
import Architecture.Kernel.Axioms
import Architecture.Semantics.Security
import Architecture.Kernel.Witness

namespace Architecture

open Lean

/-- A transitive information-flow violation: data of classification
`storeClassification` from `store` reaches `sinkComponent`, whose clearance
`sinkClearance` is strictly lower. -/
structure TransitiveFlowViolation where
  store : Id
  storeClassification : DataClassification
  sinkComponent : Id
  sinkClearance : DataClassification
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- True when a valid declassifier on `connector` permits downgrading data of
rank `srcRank`: an approved principal is the approver, the declassifier is
unexpired, it covers source ranks up to `srcRank`, and its target rank is
strictly below `srcRank`. Such a connector blocks flow at `srcRank`. -/
def declassifierBlocksRank (A : Architecture) (connector : Id) (srcRank : Nat) : Bool :=
  A.declassifiers.any (fun d =>
    d.connector == connector &&
      A.principals.any (fun p => p.id == d.approver) &&
      A.asOf <= d.expiresAt &&
      srcRank <= d.maxSourceClassification.rank &&
      d.targetClassification.rank < srcRank)

/-- One connector flow step from `u` to `v` at source rank `srcRank`:
the client flows to the server, and (for synchronous connectors only) the
server flows back to the client, unless a valid declassifier blocks it. -/
def connectorFlowStep (A : Architecture) (srcRank : Nat) (k : Connector)
    (u v : Id) : Bool :=
  match connectorClientComponent A k, connectorServerComponent A k with
  | some c, some s =>
      !declassifierBlocksRank A k.id srcRank &&
        ((u == c && v == s) || (k.mode == .sync && u == s && v == c))
  | _, _ => false

/-- One-step expansion of a frontier: all distinct connector endpoints `v`
reachable in a single `connectorFlowStep` from some frontier component. -/
def expandFlow (A : Architecture) (srcRank : Nat) (frontier : List Id) : List Id :=
  (frontier.flatMap (fun u =>
    A.connectors.flatMap (fun k =>
      match connectorClientComponent A k, connectorServerComponent A k with
      | some c, some s =>
          (if connectorFlowStep A srcRank k u s then [s] else []) ++
            (if connectorFlowStep A srcRank k u c then [c] else [])
      | _, _ => []))).eraseDups

/-- Components reachable from `frontier` within at most `n` flow steps at
source rank `srcRank`, including the frontier itself. -/
def flowReachableWithin (A : Architecture) (srcRank : Nat) : Nat → List Id → List Id
  | 0, frontier => frontier.eraseDups
  | n + 1, frontier =>
      (frontier.eraseDups ++
        flowReachableWithin A srcRank n (expandFlow A srcRank frontier)).eraseDups

/-- Components that directly read `store`. -/
def storeReaders (A : Architecture) (store : Id) : List Id :=
  (A.reads.filter (fun r => r.store == store)).map ReadAccess.reader

/-- Transitive flow violations for one classified store: every component
reachable from a direct reader (within `A.components.length + 1` steps)
whose declared clearance is strictly below the store classification. -/
def transitiveFlowViolationsForStore (A : Architecture) (sc : StoreClassification) :
    List TransitiveFlowViolation :=
  let readers := (storeReaders A sc.store).eraseDups
  let reached :=
    flowReachableWithin A sc.classification.rank (A.components.length + 1) readers
  reached.filterMap (fun c =>
    match clearanceFor A c with
    | some cl =>
        if cl.rank < sc.classification.rank then
          some ⟨sc.store, sc.classification, c, cl⟩
        else none
    | none => none)

/-- All transitive flow violations over every classified store. -/
def transitiveFlowViolations (A : Architecture) : List TransitiveFlowViolation :=
  A.dataClassifications.flatMap (transitiveFlowViolationsForStore A)

/-- Transitive information-flow policy: no classified store's data reaches a
lower-clearance component through any connector path. -/
def ifcPolicyOk (A : Architecture) : Bool :=
  transitiveFlowViolations A == []

namespace Examples.InformationFlow

open Architecture

/-- A two-hop transitive leak: `orders` reads the confidential `orders.db`
and flows to `mid` (confidential clearance) over `orders-to-mid`, then to
`web` (public clearance) over `mid-to-web`. `web` does not directly read
`orders.db`. -/
def transitiveLeakArchitecture : Architecture :=
  { baseArchitecture with
    components := ["web", "orders", "mid"]
    ports :=
      [ ⟨"orders.mid.req", "orders", .required⟩
      , ⟨"mid.orders.prov", "mid", .provided⟩
      , ⟨"mid.web.req", "mid", .required⟩
      , ⟨"web.mid.prov", "web", .provided⟩ ]
    connectors :=
      [ ⟨"orders-to-mid", "orders.mid.req", "mid.orders.prov", .async⟩
      , ⟨"mid-to-web", "mid.web.req", "web.mid.prov", .async⟩ ]
    reads := [⟨"orders", "orders.db"⟩]
    dataClassifications := [⟨"orders.db", .confidentialData⟩]
    componentClearances :=
      [ ⟨"web", .publicData⟩
      , ⟨"orders", .confidentialData⟩
      , ⟨"mid", .confidentialData⟩ ] }

theorem web_not_direct_reader :
    "web" ∉ storeReaders transitiveLeakArchitecture "orders.db" := by
  decide

theorem transitive_leak_violation_mem :
    TransitiveFlowViolation.mk "orders.db" .confidentialData "web" .publicData ∈
      transitiveFlowViolations transitiveLeakArchitecture := by
  decide

theorem transitive_leak_ifcPolicyOk_false :
    ifcPolicyOk transitiveLeakArchitecture = false := by
  decide

/-- Variant: a valid declassifier on `mid-to-web` (approver `team-compliance`
is a declared principal, `expiresAt = 200 ≥ asOf = 100`, covering confidential
sources and targeting public) blocks the second hop, so no leak remains. -/
def declassifiedArchitecture : Architecture :=
  { transitiveLeakArchitecture with
    declassifiers :=
      [⟨"mid-to-web", .confidentialData, .publicData, "team-compliance", 200⟩] }

theorem declassified_ifcPolicyOk_true :
    ifcPolicyOk declassifiedArchitecture = true := by
  decide

theorem declassified_no_violations :
    transitiveFlowViolations declassifiedArchitecture = [] := by
  decide

/-- Variant: the declassifier on `mid-to-web` is expired (`50 < asOf = 100`),
so it does not block the leak. -/
def expiredDeclassifierArchitecture : Architecture :=
  { transitiveLeakArchitecture with
    declassifiers :=
      [⟨"mid-to-web", .confidentialData, .publicData, "team-compliance", 50⟩] }

theorem expiredDeclassifier_ifcPolicyOk_false :
    ifcPolicyOk expiredDeclassifierArchitecture = false := by
  decide

theorem expiredDeclassifier_violation_mem :
    TransitiveFlowViolation.mk "orders.db" .confidentialData "web" .publicData ∈
      transitiveFlowViolations expiredDeclassifierArchitecture := by
  decide

end Examples.InformationFlow

end Architecture
