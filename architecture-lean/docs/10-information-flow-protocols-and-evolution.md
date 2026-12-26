# 10 — Information Flow, Behavioral Protocols, Refinement & Safe Evolution

This chapter extends the kernel mathematics of
[09-mathematical-foundations.md](09-mathematical-foundations.md) to three
application layers and one evolution discipline:

1. **Transitive information-flow control (DIFC)** — classified data must not
   reach a lower-clearance component through *any* connector path, with
   declassifiers as the only sanctioned downgrades
   (`Semantics/InformationFlow.lean`, `Specs/InformationFlow.lean`).
2. **Behavioral protocols** — delivery guarantees, saga compensation
   geometry, and synchronous-call deadlock freedom
   (`Semantics/Protocols.lean`, `Specs/Protocols.lean`).
3. **Compositional refinement** — a concrete architecture is a homomorphism
   image of an abstract one only if ownership and placement structure are
   preserved (`Semantics/Refinement.lean`, `Specs/Refinement.lean`).
4. **Expand-and-contract migration** — a time-indexed sequence of
   architectures is zero-downtime safe only if every step preserves
   well-formedness, live provided ports, contract compatibility, and
   accounted store ownership (same two files).

Throughout, the pattern is the one established in
[09-mathematical-foundations.md](09-mathematical-foundations.md) §2: an
executable `Bool` check, an independent relational `Prop` specification
(a `*Spec`), and a proved reflection `*_eq_true_iff` between them — so the
checker that runs and the statement a reviewer audits are the same predicate.
The kernel axioms being preserved are from [01-axioms.md](01-axioms.md);
what is deliberately *not* claimed is collected in
[03-soundness-and-limits.md](03-soundness-and-limits.md); the surface API is
[07-api-reference.md](07-api-reference.md). Theorem names below are exact.

Conventions: $A$ ranges over `Architecture`; $c,s,u,v$ over component ids;
`rank` is `DataClassification.rank`; membership $x \in \ell$ is `List`
membership.

---

## 1. Transitive Information Flow Control (DIFC)

### 1.1 The classification lattice

`Kernel/Syntax.lean` fixes a four-point chain of data classifications:

```lean
inductive DataClassification where
  | publicData | internalData | confidentialData | restrictedData

def DataClassification.rank : DataClassification → Nat
  | .publicData => 0
  | .internalData => 1
  | .confidentialData => 2
  | .restrictedData => 3
```

Mathematically this is the total order (lattice)

$$
\mathtt{publicData}\;(0)\;<\;\mathtt{internalData}\;(1)\;<\;
\mathtt{confidentialData}\;(2)\;<\;\mathtt{restrictedData}\;(3),
$$

and every flow condition in the layer is a comparison of `rank`s, never of
the constructors directly — so the proofs are arithmetic (`omega`-friendly)
once the constructors are unfolded by `DataClassification.rank`. Two
declaration lists instantiate the lattice per architecture:

* `dataClassifications : List StoreClassification` —
  $\mathrm{class} : St \rightharpoonup \mathrm{Class}$ assigns each store a
  classification (resolved by first match: `classificationForStore`);
* `componentClearances : List ComponentClearance` —
  $\mathrm{clear} : C \rightharpoonup \mathrm{Class}$ assigns each component
  a clearance (resolved by first match: `clearanceFor`, specified by
  `ClearanceForSpec` with the `FirstWhere` machinery of
  [09-mathematical-foundations.md](09-mathematical-foundations.md) §2.2).

Both are *partial* assignments in the carrier: an unclassified store simply
never seeds a flow check, and a component with no clearance entry never
counts as a sink (§1.5 makes the exact consequence precise). This is the
closed-world reading of §1.3 of chapter 09: absence of a record means the
note does not participate, not that it holds every clearance.

### 1.2 Flow edges: `async` is directed, `sync` is bidirectional

A connector $k$ joins a required *client port* to a provided *server port*.
The endpoint components are resolved through port ownership
(`Semantics/Security.lean`):

```lean
def portOwnerComponent (A : Architecture) (port : Id) : Option Id :=
  (A.ports.find? (fun p => p.id == port)).map Port.owner

def connectorClientComponent (A : Architecture) (k : Connector) : Option Id :=
  portOwnerComponent A k.client

def connectorServerComponent (A : Architecture) (k : Connector) : Option Id :=
  portOwnerComponent A k.server
```

Write $c(k), s(k)$ for these (partial) endpoints. The one-step flow relation
at source rank $r$ is (`connectorFlowStep`, `Semantics/InformationFlow.lean`):

$$
\mathrm{step}_r(k, u, v) \;:=\;
\neg\mathrm{Blocked}_r(k)\;\wedge\;
\Bigl[(u = c(k) \wedge v = s(k))
\;\vee\;
\bigl(k.\mathrm{mode} = \mathtt{sync} \wedge u = s(k) \wedge v = c(k)\bigr)\Bigr]
$$

```lean
def connectorFlowStep (A : Architecture) (srcRank : Nat) (k : Connector)
    (u v : Id) : Bool :=
  match connectorClientComponent A k, connectorServerComponent A k with
  | some c, some s =>
      !declassifierBlocksRank A k.id srcRank &&
        ((u == c && v == s) || (k.mode == .sync && u == s && v == c))
  | _, _ => false
```

Three design decisions are visible in the formula, and all three matter
operationally:

1. **Asymmetry of `async`.** An asynchronous connector contributes exactly
   one directed edge, $c(k) \to s(k)$: the client publishes, the server
   consumes, data flows downhill with the message. There is no implicit
   back-edge, because an async reply would be a *separate* connector the
   architect must declare.
2. **Bidirectionality of `sync`.** A synchronous connector contributes
   *both* edges $c(k) \to s(k)$ and $s(k) \to c(k)$: a request/response call
   carries the request one way and the response (which may embed the
   confidential data the server just read) the other way. Information-flow
   analysis that only followed the request direction would be unsound for
   exactly the systems this kernel targets.
3. **Unresolved endpoints contribute nothing.** If either port does not
   resolve through `A.ports`, the step is `false`. (Under the hypotheses of
   §1.6 the endpoints *are* declared components; without them the check is
   still sound in the bounded $\Rightarrow$ direction, merely incomplete —
   see [09-mathematical-foundations.md](09-mathematical-foundations.md) §4.4.)

The rank $r$ is carried unchanged along a whole walk: it is the
classification of the *source store*, fixed at seeding time. Downgrading is
never gradual — a connector either blocks the flow at rank $r$ entirely
(§1.3) or passes rank-$r$ data onward at rank $r$.

The specification layer restates this relationally, without any matching:

```lean
def FlowEdgeSpec (A : Architecture) (srcRank : Nat) (u v : Id) : Prop :=
  ∃ k ∈ A.connectors,
    ¬ DeclassifierBlocksSpec A k.id srcRank ∧
      ((ConnectorClientSpec A k (some u) ∧ ConnectorServerSpec A k (some v)) ∨
        (k.mode = .sync ∧ ConnectorClientSpec A k (some v) ∧
          ConnectorServerSpec A k (some u)))
```

with the reflection `connectorFlowStep_eq_true_iff`, and
`connectorClientComponent_eq_iff` / `connectorServerComponent_eq_iff`
transporting the executable endpoint lookups to
`ConnectorClientSpec` / `ConnectorServerSpec`.

### 1.3 Declassifiers: the only sanctioned downgrade

A `Declassifier` record (`Kernel/Syntax.lean`) is a *time-bounded,
principal-approved* license to stop rank-$r$ flow on one connector:

```lean
structure Declassifier where
  connector : Id
  maxSourceClassification : DataClassification
  targetClassification : DataClassification
  approver : Id
  expiresAt : Nat
```

`declassifierBlocksRank A k r` holds iff *some* declared declassifier $d$
satisfies all five gating conditions simultaneously:

$$
\begin{aligned}
\mathrm{Blocked}_r(k) :\iff \exists d \in \mathrm{declassifiers},\;
& d.\mathrm{connector} = k \\
{}\wedge\; & d.\mathrm{approver} \in \mathrm{principals}(\mathrm{id}) \\
{}\wedge\; & A.\mathrm{asOf} \le d.\mathrm{expiresAt} \\
{}\wedge\; & r \le \mathrm{rank}(d.\mathrm{maxSourceClassification}) \\
{}\wedge\; & \mathrm{rank}(d.\mathrm{targetClassification}) < r
\end{aligned}
$$

```lean
def declassifierBlocksRank (A : Architecture) (connector : Id) (srcRank : Nat) : Bool :=
  A.declassifiers.any (fun d =>
    d.connector == connector &&
      A.principals.any (fun p => p.id == d.approver) &&
      A.asOf <= d.expiresAt &&
      srcRank <= d.maxSourceClassification.rank &&
      d.targetClassification.rank < srcRank)
```

Each conjunct kills a distinct abuse:

* **`connector`** — the license is per-edge; a declassifier for one hop does
  not sanitize neighbouring hops.
* **`approver` is a declared `Principal`** — an undeclared approver string
  is worthless; accountability must name a principal the architecture
  actually declares (`principals`, with its `PrincipalKind`).
* **`A.asOf ≤ expiresAt`** — the license is checked against the
  architecture's own evaluation instant (`asOf`), so an expired declassifier
  silently stops blocking and the violation reappears (worked example in
  §1.4). Time here is the model's logical clock, not wall-clock: advancing
  `asOf` is how a reviewer asks "would this still hold at $t$?".
* **`r ≤ rank(maxSourceClassification)`** — coverage: the license covers
  source ranks *up to* its declared maximum. A declassifier licensed for
  `internalData` (1) does not cover a `confidentialData` (2) source.
* **`rank(targetClassification) < r`** — strict downgrade: the license must
  actually lower the classification. A "declassifier" targeting the same or
  a higher rank blocks nothing, because it does not declassify anything.

The specification is `DeclassifierBlocksSpec` with reflection
`declassifierBlocksRank_eq_true_iff`. Note what blocking *means* in
`connectorFlowStep`: the negated `Blocked` conjunct guards the whole step,
so a blocking declassifier removes **both** directions of a `sync`
connector at rank $r$, and the single direction of an `async` one. The
semantics is "this connector is not a conduit for rank-$r$ data", not
"this connector rewrites the data's label and forwards it" — downstream
components simply never receive the flow, which is the conservative reading.

### 1.4 Worked example: a two-hop transitive leak

`Examples.InformationFlow.transitiveLeakArchitecture` (in
`Semantics/InformationFlow.lean`) is `baseArchitecture` with a broker
inserted:

* components `["web", "orders", "mid"]`;
* ports `orders.mid.req` (`required`, owner `orders`),
  `mid.orders.prov` (`provided`, owner `mid`),
  `mid.web.req` (`required`, owner `mid`),
  `web.mid.prov` (`provided`, owner `web`);
* connectors, both `async`:
  `orders-to-mid` ($orders \to mid$) and `mid-to-web` ($mid \to web$);
* reads: only `⟨"orders", "orders.db"⟩` — `web` does **not** directly read
  the store (`web_not_direct_reader`);
* `dataClassifications := [⟨"orders.db", .confidentialData⟩]` (rank 2);
* clearances: `web ↦ publicData` (0), `orders ↦ confidentialData` (2),
  `mid ↦ confidentialData` (2).

The flow computation seeds from the *direct readers* of the store
(`storeReaders A "orders.db" = ["orders"]`) and expands at the fixed source
rank $r = \mathrm{rank}(\mathtt{confidentialData}) = 2$:

$$
\{\mathtt{orders}\}
\xrightarrow{\ \mathtt{orders\!-\!to\!-\!mid}\ }
\{\mathtt{orders}, \mathtt{mid}\}
\xrightarrow{\ \mathtt{mid\!-\!to\!-\!web}\ }
\{\mathtt{orders}, \mathtt{mid}, \mathtt{web}\}.
$$

`web` is reached in two hops, and
$\mathrm{rank}(\mathrm{clear}(\mathtt{web})) = 0 < 2$, so
`transitiveFlowViolationsForStore` emits
`⟨"orders.db", .confidentialData, "web", .publicData⟩`
(`TransitiveFlowViolation.mk`), proved by
`transitive_leak_violation_mem`, and `ifcPolicyOk = false`
(`transitive_leak_ifcPolicyOk_false`). No direct read by `web` exists —
the leak is purely *transitive*, which is exactly the class of bug a
direct-access check (the kernel's `dataSovereignty` plus the security
layer's direct-access violations) cannot see.

The same example with a declassifier on the second hop,
`declassifiedArchitecture` adds
`⟨"mid-to-web", .confidentialData, .publicData, "team-compliance", 200⟩`:
approver `team-compliance` is a declared principal of `baseArchitecture`,
$A.\mathrm{asOf} = 100 \le 200$, $r = 2 \le \mathrm{rank}(\mathtt{confidentialData}) = 2$,
and $\mathrm{rank}(\mathtt{publicData}) = 0 < 2$ — all five gates pass, the
$mid \to web$ step is blocked, `web` is never reached, and
`declassified_no_violations` / `declassified_ifcPolicyOk_true` hold.
Flipping only the expiry to $50 < 100$ (`expiredDeclassifierArchitecture`)
fails the `asOf ≤ expiresAt` gate, the block evaporates, and the identical
violation returns (`expiredDeclassifier_violation_mem`,
`expiredDeclassifier_ifcPolicyOk_false`). The declassifier is doing real,
time-indexed work — it is not a comment.

### 1.5 The executable check

The check is a bounded frontier expansion seeded per classified store:

```lean
def expandFlow (A : Architecture) (srcRank : Nat) (frontier : List Id) : List Id :=
  (frontier.flatMap (fun u =>
    A.connectors.flatMap (fun k =>
      match connectorClientComponent A k, connectorServerComponent A k with
      | some c, some s =>
          (if connectorFlowStep A srcRank k u s then [s] else []) ++
            (if connectorFlowStep A srcRank k u c then [c] else [])
      | _, _ => []))).eraseDups

def flowReachableWithin (A : Architecture) (srcRank : Nat) : Nat → List Id → List Id
  | 0, frontier => frontier.eraseDups
  | n + 1, frontier =>
      (frontier.eraseDups ++
        flowReachableWithin A srcRank n (expandFlow A srcRank frontier)).eraseDups
```

```lean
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

def transitiveFlowViolations (A : Architecture) : List TransitiveFlowViolation :=
  A.dataClassifications.flatMap (transitiveFlowViolationsForStore A)

def ifcPolicyOk (A : Architecture) : Bool :=
  transitiveFlowViolations A == []
```

Reads of the formula matter:

* **Seeds are readers, not writers.** Flow starts at components that
  *directly read* the store (`storeReaders`, from `A.reads`). The kernel's
  `dataSovereignty` already forces the sole writer to be the store owner;
  the transitive question is where the data goes *after* a legitimate read.
* **The horizon is $|C| + 1$** (`A.components.length + 1` expansions at
  source rank `sc.classification.rank`). §1.6 proves this horizon complete;
  the $+1$ is the same slack as in chapter 09 §4.
* **The sink test is strict**: $\mathrm{rank}(\mathrm{clear}(c)) <
  \mathrm{rank}(\mathrm{class}(\mathrm{store}))$. Equal clearance is fine —
  confidential may flow to confidential.
* **No clearance, no violation.** `clearanceFor A c = none` yields `none`:
  a component with no declared clearance is invisible as a sink. This is a
  deliberate closed-world boundary, faithfully mirrored in the
  specification (`NonInterferenceSpec` quantifies only over sinks with a
  `ClearanceForSpec A v (some cl)`), and it is the kind of limit catalogued
  in [03-soundness-and-limits.md](03-soundness-and-limits.md): the theorem
  of §1.6 is exact *for the declared model*, and declaring clearances for
  every component is a modelling obligation, not something the check can
  invent.

### 1.6 Specification and unbounded-completeness walkthrough

The declarative walk relation is `FlowReachesIn` (an inductive over
`FlowEdgeSpec`, steps counted — see chapter 09 §4.1 for the pattern), and
the unbounded property is:

```lean
def NonInterferenceSpec (A : Architecture) : Prop :=
  ∀ sc ∈ A.dataClassifications, ∀ (k : Nat) (u v : Id) (cl : DataClassification),
    u ∈ storeReaders A sc.store →
    FlowReachesIn A sc.classification.rank k u v →
    ClearanceForSpec A v (some cl) →
    ¬ cl.rank < sc.classification.rank
```

i.e. for *every* length $k$ (no bound), no flow walk of any length carries
rank-$\mathrm{class}$ data from a direct reader to a strictly-lower-clearance
component. The hypothesis making the bounded search complete:

```lean
def FlowEndpointsDeclared (A : Architecture) : Prop :=
  (∀ k ∈ A.connectors, ∀ c, connectorClientComponent A k = some c →
    c ∈ A.components) ∧
  (∀ k ∈ A.connectors, ∀ c, connectorServerComponent A k = some c →
    c ∈ A.components) ∧
  (∀ r ∈ A.reads, r.reader ∈ A.components)
```

**Theorem** (`ifcPolicyOk_eq_true_iff_nonInterference`):

$$
\mathrm{ifcPolicyOk}\;A = \top
\;\Longleftrightarrow\;
\mathrm{NonInterferenceSpec}\;A
\qquad\text{under } \mathrm{FlowEndpointsDeclared}\;A.
$$

*Proof walkthrough.* The chain of reflections feeding it is
`declassifierBlocksRank_eq_true_iff` → `connectorFlowStep_eq_true_iff` →
`mem_expandFlow_iff` → `mem_flowReachableWithin_iff` (bounded membership
$\iff$ $\exists f \in \mathrm{frontier}, \exists k \le n$,
`FlowReachesIn … k f x`) → `mem_storeReaders_iff` →
`mem_transitiveFlowViolationsForStore_iff` →
`mem_transitiveFlowViolations_iff`. Two directions:

**(⇒) checks-found-nothing ⇒ unbounded non-interference** (the completeness
direction, needs `FlowEndpointsDeclared`). Given a hypothetical unbounded
walk of length $k$ from a reader $u$ to a lower-clearance sink $v$:

1. $u \in A.\mathrm{components}$: from `mem_storeReaders_iff`, some read
   record $r$ has $r.\mathrm{reader} = u$; the third clause of
   `FlowEndpointsDeclared` places $r.\mathrm{reader}$ in `components`.
2. **Shorten.** `FlowReachesIn.exists_bounded_of_declared` produces
   $k' \le |C| + 1$ with `FlowReachesIn … k' u v`. Internally: case $k = 0$
   is kept as $0$; for $k \ge 1$, convert to a `FlowWalk`
   (`FlowReachesIn.toFlowWalk`), apply
   `FlowWalk.exists_nodup_of_nonempty` (strong induction deleting cycles —
   chapter 09 §4.2) to get a duplicate-free walk of length
   $\le k$, keep every node inside `components` via
   `FlowWalk.nodes_mem_of_declared` (using
   `flowEdgeSpec_endpoints_mem_components` and the first two clauses of
   `FlowEndpointsDeclared`), so `nodup_length_le_of_forall_mem` bounds its
   length by $|C|$, and convert back (`FlowWalk.toFlowReachesIn`). The
   obtained $k'$ satisfies $k' \le |C| \le |C| + 1$.
3. **Realize as a violation.** With $k' \le |C| + 1$, clearance
   `ClearanceForSpec A v (some cl)` and $cl.\mathrm{rank} <
   sc.\mathrm{classification}.\mathrm{rank}$,
   `mem_transitiveFlowViolations_iff` places
   `⟨sc.store, sc.classification, v, cl⟩ ∈ transitiveFlowViolations A`.
4. But `ifcPolicyOk A = true` means (`beq_iff_eq`)
   `transitiveFlowViolations A = []`; membership in `[]` is `False` —
   contradiction. Hence $\neg\, cl.\mathrm{rank} < \mathrm{sc}.\mathrm{rank}$.

**(⇐) unbounded non-interference ⇒ check passes** (hypothesis-free). To show
`transitiveFlowViolations A = []` (`List.eq_nil_iff_forall_not_mem`), take
any violation $w$; `mem_transitiveFlowViolations_iff` decomposes it into a
classified store $sc$, a bounded walk ($k \le |C| + 1$, which
`NonInterferenceSpec` doesn't even need), a sink clearance, and the strict
rank inequality — precisely the four hypotheses of `NonInterferenceSpec`,
which yields the negation of that inequality. Contradiction.

So, exactly as in chapter 09 §4.4: *found ⇒ real* is free; *real ⇒ found*
is the pigeonhole argument, and `FlowEndpointsDeclared` is the load-bearing
premise. The audit trail lists this theorem in `scripts/AxiomAudit.lean`
(`#print axioms Architecture.ifcPolicyOk_eq_true_iff_nonInterference`).

---

## 2. Behavioral Protocols & Sync Deadlock Freedom

Information flow is about *where data may go*; protocols are about *how
messages may be delivered and called*. `Semantics/Protocols.lean` polices
three violation families, collected in one inductive:

```lean
inductive ProtocolViolation where
  | nonIdempotentAtLeastOnce (connector : Id)
  | invalidCompensationDirection (connector : Id) (compensator : Id)
  | syncDeadlockCycle (component : Id)
```

### 2.1 Delivery guarantees and the idempotency requirement

The carrier records, per connector (`ConnectorProtocol` in
`Kernel/Syntax.lean`):

```lean
inductive DeliveryGuarantee where
  | atMostOnce | atLeastOnce | exactlyOnce

structure ConnectorProtocol where
  connector : Id
  delivery : DeliveryGuarantee
  idempotent : Bool
  ordered : Bool
  compensatingConnector : Option Id := none
```

Read the guarantees as claims about the transport's redelivery behaviour:
`atMostOnce` may lose but never duplicates; `atLeastOnce` never loses but
may redeliver (a retry after a lost acknowledgement is applied twice);
`exactlyOnce` claims neither. The policed rule is the classic consequence
for the middle case:

> **`atLeastOnce` on an `async` connector requires `idempotent = true`.**

Formally (`nonIdempotentAsync`):

$$
\mathrm{NonIdem}(cp) := cp.\mathrm{delivery} = \mathtt{atLeastOnce}
\;\wedge\; cp.\mathrm{idempotent} = \mathtt{false}
\;\wedge\; \mathrm{mode}(\mathrm{connectorById}(cp.\mathrm{connector})) = \mathtt{async}
$$

```lean
def connectorById (A : Architecture) (cid : Id) : Option Connector :=
  A.connectors.find? (fun k => k.id == cid)

def nonIdempotentAsync (A : Architecture) (cp : ConnectorProtocol) : Bool :=
  cp.delivery == .atLeastOnce && !cp.idempotent &&
    match connectorById A cp.connector with
    | some k => k.mode == .async
    | none => false
```

Why only `async`? On a synchronous call, a retry is a *new* caller-visible
request/response exchange; the caller chose to re-issue. On an async
channel, redelivery is transport-internal and invisible to the sender:
the receiver applies the message again unless its handler is idempotent.
Hence the check's shape — and its exact scope, worth stating plainly:

* `atMostOnce` and `exactlyOnce` protocols are **not** required to declare
  idempotency by this layer (an `exactlyOnce` *claim* is recorded, not
  mechanism-verified here — there is no field for *how* it is achieved);
* a `sync` `atLeastOnce` non-idempotent protocol is not flagged;
* an unresolved connector id is not flagged (`none ↦ false`);
* the `ordered` field is *recorded but not policed* by this layer: no
  theorem in `Semantics/Protocols.lean` or `Specs/Protocols.lean` reads
  `.ordered`. Ordering guarantees, if required, are a policy/validation
  concern ([07-api-reference.md](07-api-reference.md)), not part of
  `protocolsOk`.

The reflection chain is `connectorById_eq_iff` (the lookup, specified via
`FirstWhere`/`FirstMatch`), `nonIdempotentAsync_eq_true_iff`,
`nonIdempotentViolationOf_eq_some_iff`, and
`mem_nonIdempotentAtLeastOnceViolations_iff`, landing in the specification

```lean
def NonIdempotentAsyncSpec (A : Architecture) (cid : Id) : Prop :=
  ∃ cp ∈ A.connectorProtocols, cp.connector = cid ∧
    cp.delivery = .atLeastOnce ∧ cp.idempotent = false ∧
      ∃ k, ConnectorByIdLookup A cid (some k) ∧ k.mode = .async
```

and each offending protocol contributes
`ProtocolViolation.nonIdempotentAtLeastOnce cp.connector` to
`nonIdempotentAtLeastOnceViolations`.

### 2.2 Saga compensators: reverse-direction geometry

When a multi-step saga step on connector $k$ must be undone, the declared
`compensatingConnector` must *call back the other way*: the compensator is
invoked by the original server and acts upon the original client. With
$c_1 = c(k), s_1 = s(k)$ for $k$ and $c_2 = c(\mathrm{comp}),
s_2 = s(\mathrm{comp})$ for the compensator, the required geometry is the
endpoint swap

$$
c_2 = s_1 \;\wedge\; s_2 = c_1
$$

```lean
def compensationReversesEndpoints (A : Architecture) (k comp : Connector) : Bool :=
  match connectorClientComponent A k, connectorServerComponent A k,
      connectorClientComponent A comp, connectorServerComponent A comp with
  | some c1, some s1, some c2, some s2 => c2 == s1 && s2 == c1
  | _, _, _, _ => false
```

```
        k (async)                comp (any mode)
  c1 ───────────────► s1        s1=c2 ───────────────► s2=c1
   client            server      server-as-client      client-as-server
```

The mode of the compensator is unconstrained (a synchronous callback is
the usual saga shape — see `payments-to-orders` in §2.4); only the
component geometry is checked. `invalidCompensationPair` flags
$(cp.\mathrm{connector}, \mathrm{compId})$ exactly when both connectors
resolve and the swap fails; unresolved names produce no pair (mirrored
exactly in the specs `CompensationReversesSpec`,
`InvalidCompensationPairSpec`, `InvalidCompensationSpec`, with reflections
`compensationReversesEndpoints_eq_true_iff`,
`compensationReversesEndpoints_eq_false_of_not_spec`,
`invalidCompensationPair_eq_some_iff`,
`invalidCompensationViolationOf_eq_some_iff`,
`mem_invalidCompensationViolations_iff`). A compensator that merely
*mentions* the right components in the wrong roles — e.g. pointing at an
unrelated connector, as in `wrongCompensatorArchitecture` (§2.4) — is
caught, because $c_2 = s_1 \wedge s_2 = c_1$ is a conjunction of both
endpoint equalities, not a set-membership test.

### 2.3 Synchronous call-graph cycle detection

Synchronous calls compose into a directed call graph: edge $u \to v$ iff
some `sync` connector has client component $u$ and server component $v$.

```lean
def SyncCallEdge (A : Architecture) (u v : Id) : Prop :=
  ∃ k ∈ A.connectors, k.mode = .sync ∧
    connectorClientComponent A k = some u ∧ connectorServerComponent A k = some v
```

A cycle in this graph is a potential deadlock: $c$ calls (transitively)
back into itself while its original request is still outstanding.
`hasSyncCycleFrom A c` is the executable bounded search — expand the
*one-step* successors of $c$ (forcing length $\ge 1$) to depth $|C| + 1$ and
ask whether $c$ reappears:

```lean
def syncCallTargets (A : Architecture) (u : Id) : List Id :=
  (A.connectors.filter (fun k => k.mode == .sync)).filterMap (syncCallTargetOf A u)

def expandSync (A : Architecture) (frontier : List Id) : List Id :=
  (frontier.flatMap (syncCallTargets A)).eraseDups

def syncReachableWithin (A : Architecture) : Nat → List Id → List Id
  | 0, frontier => frontier.eraseDups
  | n + 1, frontier =>
      (frontier.eraseDups ++ syncReachableWithin A n (expandSync A frontier)).eraseDups

def hasSyncCycleFrom (A : Architecture) (c : Id) : Bool :=
  (syncReachableWithin A (A.components.length + 1) (expandSync A [c])).contains c

def syncDeadlockComponents (A : Architecture) : List Id :=
  A.components.filter (hasSyncCycleFrom A)
```

The spec layer mirrors §1.6's pattern for modules (chapter 09 §4):
`mem_syncCallTargets_iff`, `mem_expandSync_iff`, the inductive
`SyncReachesIn`, `mem_syncReachableWithin_iff`, and the bounded spec

```lean
def HasSyncCycleFromSpec (A : Architecture) (c : Id) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ A.components.length + 2 ∧ SyncReachesIn A k c c
```

with `hasSyncCycleFrom_eq_true_iff`. The unbounded property forgets the
upper bound:

```lean
def HasSyncCycleSpec (A : Architecture) (c : Id) : Prop :=
  ∃ k, 1 ≤ k ∧ SyncReachesIn A k c c

def SyncEdgesDeclared (A : Architecture) : Prop :=
  ∀ k ∈ A.connectors, ∀ u v,
    connectorClientComponent A k = some u → connectorServerComponent A k = some v →
      u ∈ A.components ∧ v ∈ A.components
```

**Theorem** (`hasSyncCycleFrom_iff_cycle`): under `SyncEdgesDeclared A` and
$c \in A.\mathrm{components}$,

$$
\mathrm{hasSyncCycleFrom}\;A\;c = \top
\;\Longleftrightarrow\;
\exists k \ge 1,\ \mathrm{SyncReachesIn}\;A\;k\;c\;c .
$$

*Proof walkthrough.* Bounded ⇒ unbounded: drop the upper bound
(`hasSyncCycleFrom_eq_true_iff`). Unbounded ⇒ bounded: take a positive-length
`SyncReachesIn A k c c`; convert to a `SyncWalk`
(`SyncReachesIn.toSyncWalk`); it is nonempty since $k \ge 1$; shorten with
`SyncWalk.exists_nodup_of_nonempty` (the same strong-induction cycle
deletion as `Walk.exists_nodup_of_nonempty` — `SyncWalk.exists_shorter_of_not_nodup`
via `SyncWalk.split_at`); every node lies in `A.components` by
`SyncWalk.nodes_mem_of_declared` (via `SyncCallEdge.declared` and
`SyncEdgesDeclared`); `nodup_length_le_of_forall_mem` bounds the simple walk
by $|C|$; convert back (`SyncWalk.toSyncReachesIn`). The resulting cycle
length $k'$ satisfies $1 \le k' \le |C| \le |C| + 2$, landing inside
`HasSyncCycleFromSpec` — the peel-one-step-plus-horizon accounting of
chapter 09 §4.1. Note `SyncEdgesDeclared` quantifies over *all* connectors
(not only `sync` ones) as stated; applying it to async connectors is
harmless slack in the hypothesis.

### 2.4 The combined policy and worked examples

```lean
def protocolViolations (A : Architecture) : List ProtocolViolation :=
  nonIdempotentAtLeastOnceViolations A ++ invalidCompensationViolations A ++
    (syncDeadlockComponents A).map ProtocolViolation.syncDeadlockCycle

def protocolsOk (A : Architecture) : Bool := protocolViolations A == []
```

`mem_protocolViolations_iff` identifies membership with the three-way
disjunction `ProtocolViolationSpec`, hence
`protocolsOk_eq_true_iff : protocolsOk A = true ↔ ProtocolsOkSpec A` with
`ProtocolsOkSpec A := ∀ v, ¬ ProtocolViolationSpec A v`. The usable form:

**Theorem** (`protocolsOk_eq_true_iff_of_declared`): under
`SyncEdgesDeclared A`,

$$
\begin{aligned}
\mathrm{protocolsOk}\;A = \top \iff\ &
\bigl(\forall v,\ \neg \exists cid,\ v = \mathtt{nonIdempotentAtLeastOnce}\ cid
  \wedge \mathrm{NonIdempotentAsyncSpec}\ A\ cid\bigr) \\
{}\wedge\ &\bigl(\forall v,\ \neg \exists c_1 c_2,\ v =
  \mathtt{invalidCompensationDirection}\ c_1\ c_2
  \wedge \mathrm{InvalidCompensationSpec}\ A\ c_1\ c_2\bigr) \\
{}\wedge\ &\bigl(\forall c \in A.\mathrm{components},\
  \neg \mathrm{HasSyncCycleSpec}\ A\ c\bigr).
\end{aligned}
$$

*Walkthrough.* Forward: assume `protocolsOk A = true`. The first two
conjuncts are `ProtocolsOkSpec` restricted to the corresponding disjuncts
(`Or.inl`, `Or.inr (Or.inl …)`). For the third, if $c \in \mathrm{components}$
lay on a positive-length cycle, `hasSyncCycleFrom_iff_cycle` (with
`SyncEdgesDeclared A`) would make `hasSyncCycleFrom A c = true`, i.e.
`HasSyncCycleFromSpec A c` by `hasSyncCycleFrom_eq_true_iff`, i.e.
`CyclicComponentSpec A c` with $c \in \mathrm{components}$ — the third
disjunct of `ProtocolViolationSpec`, contradicting `ProtocolsOkSpec`.
Backward: assume the three conjuncts and a `ProtocolViolationSpec v`;
case-split on the disjunction. The first two die by the matching conjunct;
the third gives `CyclicComponentSpec A c = ⟨hc1, hc2⟩` with $c$ declared,
bounded spec $hc2$ goes through `hasSyncCycleFrom_eq_true_iff` to
`hasSyncCycleFrom A c = true`, then `hasSyncCycleFrom_iff_cycle` to an
unbounded cycle, contradicting the third conjunct at $c$. Only the third
family needs the declaredness hypothesis — the first two are exact
reflections with no hypotheses, as the proof shows by using them directly.

The examples (`Examples.Protocols`) exercise each family in isolation on
one base architecture — ports `protocolPorts`, connectors
`protocolConnectors`: `web-to-orders` (`sync`),
`orders-to-payments` (`async`), `payments-to-orders` (`sync`,
endpoint-reversing compensator: $c_2 = \mathtt{payments} = s_1$,
$s_2 = \mathtt{orders} = c_1$).

* **Clean:** `validProtocolsArchitecture` — `atMostOnce` sync call,
  idempotent `atLeastOnce` async events with compensator wired correctly;
  `valid_compensationReverses`, `valid_nonIdempotentAtLeastOnceViolations_nil`,
  `valid_invalidCompensationViolations_nil`, `valid_syncDeadlockComponents_nil`,
  `valid_protocolViolations_nil`, `valid_protocolsOk`.
* **Idempotency removed** (`nonIdempotentArchitecture`): flipping
  `orders-to-payments` to `idempotent = false` yields exactly
  `[nonIdempotentAtLeastOnce "orders-to-payments"]`
  (`nonIdempotent_protocolViolations_eq`).
* **Wrong compensator** (`wrongCompensatorArchitecture`): pointing the
  compensator at `web-to-orders` breaks the swap
  ($s_1 = \mathtt{payments} \neq \mathtt{web} = c_2$), yielding
  `[invalidCompensationDirection "orders-to-payments" "web-to-orders"]`
  (`wrongCompensator_protocolViolations_eq`).
* **Sync cycle** (`syncCycleArchitecture`): adding `orders-to-web` (`sync`)
  closes $web \to orders \to web$; `payments` is *not* flagged (it calls
  `orders` synchronously as compensator but nothing calls back into
  `payments` synchronously — its inbound edge is the async event).
  `syncDeadlockComponents = ["web", "orders"]`
  (`syncCycle_syncDeadlockComponents_eq`),
  `protocolViolations = [syncDeadlockCycle "web", syncDeadlockCycle "orders"]`.

---

## 3. Compositional Refinement Homomorphisms

### 3.1 `RefinementMap`: three partial maps

Refinement relates a *concrete* architecture (the thing you built) to an
*abstract* one (the thing you promised), under an explicitly declared
correspondence:

```lean
structure IdMapping where
  concrete : Id
  abstract : Id

structure RefinementMap where
  componentMap : List IdMapping := []
  storeMap : List IdMapping := []
  unitMap : List IdMapping := []
```

Each list is a partial function $\mu_C, \mu_{St}, \mu_U$ read by **first
match** (`lookupMapping`, the `find?`-then-map idiom, specified by
`LookupMappingSpec`/`lookupMapping_eq_iff`):

```lean
def lookupMapping (ms : List IdMapping) (c : Id) : Option Id :=
  (ms.find? (fun m => m.concrete == c)).map IdMapping.abstract
```

"Homomorphism" here is used in the database/Galois sense: a map between
models that *preserves the designated structure* — here store ownership of
writers and placements — and is *well-defined* into the abstract sorts.
Notably it is **many-to-one**: that is the point of decomposition (§3.3).
Nothing requires surjectivity onto the abstract architecture, an inverse
map, or preservation of sorts the layer does not mention (reads,
connectors, scenarios, goals are not part of this refinement notion — §3.4).

### 3.2 The eight `RefinementIssue` conditions

`refinementIssues concrete abstract m` concatenates, in this order,
per-component, per-store, per-write, per-unit, and per-placement issues:

$$
\mathrm{issues} = \mathrm{compIssues} \mathbin{++} \mathrm{storeIssues}
\mathbin{++} \mathrm{writeIssues} \mathbin{++} \mathrm{unitIssues}
\mathbin{++} \mathrm{placementIssues},
\qquad
\mathrm{refines} :\iff \mathrm{issues} = [].
$$

| # | constructor | generator | condition (spec reading) |
|---|---|---|---|
| 1 | `unmappedComponent c` | `componentMappingIssues`, `writeRefinementIssues` | $c$ is a concrete component (or writer of a concrete write) and $\mu_C(c) = \mathtt{none}$ |
| 2 | `unknownAbstractComponent c a` | `componentMappingIssues` | $c$ concrete component, $\mu_C(c) = a$, $a \notin \mathrm{abstract.components}$ |
| 3 | `unmappedStore s` | `storeMappingIssues`, `writeRefinementIssues` | $s$ is a concrete store (or written store) and $\mu_{St}(s) = \mathtt{none}$ |
| 4 | `unknownAbstractStore s a` | `storeMappingIssues` | $s$ concrete store, $\mu_{St}(s) = a$, no abstract store has id $a$ |
| 5 | `writeSovereigntyBroken cw cs aw as` | `writeRefinementIssues` | concrete write $(cw \to cs)$, $\mu_C(cw) = aw$, $\mu_{St}(cs) = as$, but $\mathrm{findOwner}(\mathrm{abstract.storeOwners}, as) \neq aw$ |
| 6 | `unmappedUnit u` | `unitMappingIssues` | $u \in \mathrm{concrete.deploymentUnits}$, $\mu_U(u) = \mathtt{none}$ |
| 7 | `unknownAbstractUnit u a` | `unitMappingIssues` | $u$ concrete unit, $\mu_U(u) = a$, $a \notin \mathrm{abstract.deploymentUnits}$ |
| 8 | `unreflectedPlacement cc cu` | `placementRefinementIssues` | concrete placement $(cc, cu)$, $\mu_C(cc) = ac$, $\mu_U(cu) = au$, both defined, but $(ac, au)$ is not an abstract placement |

Two subtleties in the generators, both visible in the spec
(`RefinementIssueSpec`, `Specs/Refinement.lean`):

* **Write issues double-report unmapped endpoints.** `writeRefinementIssues`
  emits `.unmappedComponent` / `.unmappedStore` for writes whose writer or
  store has no mapping (both if both are missing) — hence the spec's
  disjunctive antecedents ("component *or* writer"). The issue *list* may
  therefore contain duplicates; `refines` only tests emptiness.
* **Unreflected placement requires both endpoints mapped.**
  `placementRefinementIssues` returns `[]` if either lookup is `none` —
  the missing mapping is already reported by conditions 1/6, so condition 8
  fires only when a *fully mapped* placement has no abstract image.

Condition 5 is the substantive one: it says the map *preserves the
write-sovereignty relation* of the kernel's `dataSovereignty` axiom
(chapter 09 §3.4) — the abstract image of every concrete writer must be
exactly the abstract owner of the abstract image of the written store.
This is a homomorphism condition on the relation
$\mathrm{Write} \subseteq C \times St$ with respect to the ownership
function $\mathrm{owner} : St \rightharpoonup C$.

Reflections: `mem_componentMappingIssues_iff`, `mem_storeMappingIssues_iff`,
`mem_writeRefinementIssues_iff`, `mem_unitMappingIssues_iff`,
`mem_placementRefinementIssues_iff`, assembled (by an eight-way case split
on the issue constructor) into `mem_refinementIssues_iff`, and

```lean
theorem refines_eq_true_iff (concrete abstract : Architecture)
    (m : RefinementMap) :
    refines concrete abstract m = true ↔ RefinesSpec concrete abstract m
-- RefinesSpec concrete abstract m := ∀ issue, ¬ RefinementIssueSpec concrete abstract m issue
```

### 3.3 Worked example: decomposing `orders`

`Examples.Refinement.refinedOrdersArchitecture` splits the abstract
component `orders` into two concrete components, `orders-api` (serves
requests, writes the store) and `orders-worker` (background work):

* components `["web", "orders-api", "orders-worker"]`, each with its own
  `componentOwners` entry;
* port `orders.api.prov` now owned by `orders-api`;
* writes/reads: `orders-api → orders.db` (the worker touches no store);
* placements: all three components in `prod-cluster`.

The map `ordersRefinementMap` is the many-to-one collapse

$$
\mu_C = \{\mathtt{web} \mapsto \mathtt{web},\ 
\mathtt{orders\!-\!api} \mapsto \mathtt{orders},\ 
\mathtt{orders\!-\!worker} \mapsto \mathtt{orders}\},\quad
\mu_{St} = \{\mathtt{orders.db} \mapsto \mathtt{orders.db}\},\quad
\mu_U = \{\mathtt{prod\!-\!cluster} \mapsto \mathtt{prod\!-\!cluster}\}.
$$

Every condition checks out: all concrete components/stores/units map into
the abstract sorts (1–4, 6, 7); the sole write maps to
$\mathtt{orders} \to \mathtt{orders.db}$, and
$\mathrm{findOwner}(\mathrm{abstract.storeOwners}, \mathtt{orders.db}) =
\mathtt{orders}$ — condition 5 holds because *both* concrete fragments map
to the one abstract owner; all three placements map to
abstract placements in `prod-cluster` (condition 8).
`valid_refines : refines refinedOrdersArchitecture baseArchitecture
ordersRefinementMap = true` and `valid_refinementIssues_nil` are proved by
`decide`.

The broken variant `brokenRefinementMap` repoints `orders-api ↦ web`.
Now condition 5 fires:
`writeSovereigntyBroken "orders-api" "orders.db" "web" "orders.db" ∈
refinementIssues …` (`broken_writeSovereignty_mem`), since `web` does not
own the abstract `orders.db`. Note the failure is *relational*, not
sortal: `web` is a perfectly good abstract component (condition 2 passes),
but mapping a writer to a non-owner breaks the homomorphism.

### 3.4 Proof walkthrough: `refines_preserves_write_sovereignty`

```lean
theorem refines_preserves_write_sovereignty {concrete abstract : Architecture}
    {m : RefinementMap} (h : refines concrete abstract m = true)
    {w : WriteAccess} (hw : w ∈ concrete.writes) :
    ∃ aw as_, lookupMapping m.componentMap w.writer = some aw ∧
      lookupMapping m.storeMap w.store = some as_ ∧
      findOwner abstract.storeOwners as_ = some aw
```

Statement: refinement *preserves write sovereignty* — every concrete write
maps to an abstract writer that owns the mapped abstract store. Note what
the theorem does **not** assume: neither architecture need be well-formed;
this is pure map logic. (Exactly the same caveat as the kernel: the
statement is about the declared records and the map.)

*Proof.* Convert $h$ to the specification via `refines_eq_true_iff`. Then
case-split on the two lookups for $w$'s endpoints:

1. $\mu_C(w.\mathrm{writer}) = \mathtt{none}$: the spec clause for
   `.unmappedComponent w.writer` has antecedent
   $(w.\mathrm{writer} \in \mathrm{concrete.components} \vee
   \exists w' \in \mathrm{concrete.writes}, w'.\mathrm{writer} =
   w.\mathrm{writer})$ — satisfied by the **right** disjunct
   `⟨w, hw, rfl⟩`. So `RefinesSpec` forbids this case: contradiction.
2. $\mu_C$ defined, $\mu_{St}(w.\mathrm{store}) = \mathtt{none}$: symmetric,
   via `.unmappedStore w.store` and `Or.inr ⟨w, hw, rfl⟩`.
3. $\mu_C(w.\mathrm{writer}) = aw$, $\mu_{St}(w.\mathrm{store}) = as$:
   by_cases on $\mathrm{findOwner}(\mathrm{abstract.storeOwners}, as) =
   \mathtt{some}\ aw$. If yes, supply the existential witnesses and done.
   If no, the spec clause for
   `.writeSovereigntyBroken w.writer w.store aw as` holds with witness
   `⟨⟨w, hw, rfl, rfl⟩, hc, hs, ho⟩` — contradiction.

The three impossible cases are exactly the three write-related spec
clauses; the proof is a *contrapositive unpacking* of `RefinesSpec`, which
is why the spec layer was worth building: the meta-theorem a reviewer
wants ("concrete writers map to abstract owners") falls out of the
definition of refinement being empty of issues, with no further
computation. The boundary is equally clear from the statement: only
*writes* are preserved. Reads, connectors, ports, goals and scenarios play
no role in `refinementIssues`, so refinement claims nothing about them —
a read that crosses owners in the concrete architecture is invisible here
(it is the diagnostics layer's `Issue.crossOwnerRead`, chapter 09 §5.4, and
the flow layer of §1, that police reads).

---

## 4. Expand-and-Contract Zero-Downtime Migration Safety

### 4.1 The step relation: `safeMigrationStep`

A migration plan is a list of architectures $A_0, A_1, \dots, A_n$. The
**expand-and-contract** discipline says: first *expand* (new version coexists
with the old — new ports, new contract minor), migrate traffic/ownership,
then *contract* (remove the old). Safety is a property of each *step*, and
the step relation is four obligations, reported as
`MigrationSafetyIssue`s:

```lean
inductive MigrationSafetyIssue where
  | beforeNotWellFormed
  | afterNotWellFormed
  | breakingPortRemoval (port : Id)
  | breakingContractChange (port : Id)
  | unmigratedStoreOwnerChange (store oldOwner newOwner : Id)
```

```lean
def safeMigrationStepIssues (before after : Architecture) :
    List MigrationSafetyIssue :=
  (if kernelOk before then [] else [.beforeNotWellFormed]) ++
    (if kernelOk after then [] else [.afterNotWellFormed]) ++
    (breakingPortRemovalIssues before after) ++
    (breakingContractChangeIssues before after) ++
    (unmigratedStoreOwnerIssues before after)

def safeMigrationStep (before after : Architecture) : Bool :=
  safeMigrationStepIssues before after == []
```

**(1) Well-formedness of both ends.** `kernelOk before` and `kernelOk after`
must hold (via `kernelOk_eq_true_iff`, `WellFormed`). No step may pass
*through* an ill-formed architecture — there is no "temporarily broken
intermediate" in this discipline, which is precisely what makes every
prefix of the plan deployable.

**(2) Active port retention** (`breakingPortRemovalIssues`). For each
provided port $p$ of `before`: if some connector in `after` still targets
$p$ (`portStillRequiredIn after p.id`: $\exists k \in \mathrm{after.connectors},
k.\mathrm{server} = p.\mathrm{id}$ — a syntactic test on the server port id)
but `after` no longer declares $p$ as a provided port, the step is breaking:

$$
p.\mathrm{direction} = \mathtt{provided}
\;\wedge\; \mathrm{Required}_{\mathrm{after}}(p)
\;\wedge\; \neg\exists q \in \mathrm{after.ports},\ q.\mathrm{id} = p \wedge q.\mathrm{direction} = \mathtt{provided}
\;\Rightarrow\; \mathtt{breakingPortRemoval}\ p.
$$

Removal is permitted exactly when it is *contracted safely*: nobody
requires the port any more, or the port still exists. Removing a required
port (`required` direction) is not policed here — provided ports are the
server's public surface, the thing clients break against.

**(3) Covariant contract compatibility** (`breakingContractChangeIssues`).
For each provided port, take the first-matching contracts
$c_{\mathrm{before}} = \mathrm{portContractFor}\ \mathrm{before}\ p$ and
$c_{\mathrm{after}} = \mathrm{portContractFor}\ \mathrm{after}\ p$; if both
exist and are incompatible, flag `breakingContractChange p`. Compatibility
(`Semantics/Contracts.lean`, `contractsCompatible`) is

$$
\mathrm{Compatible}(c_1, c_2) := c_1.\mathrm{name} = c_2.\mathrm{name}
\;\wedge\; c_1.\mathrm{major} = c_2.\mathrm{major}
\;\wedge\; c_1.\mathrm{minor} \le c_2.\mathrm{minor},
$$

instantiated here as $\mathrm{Compatible}(c_{\mathrm{before}},
c_{\mathrm{after}})$ — i.e. **forward-covariant in the minor version**:
same name, same major, minor may only *increase*. A minor bump
($1.2 \to 1.3$) is compatible (old clients' $1.1$ requirement still
$\le$ server); a major jump ($1.2 \to 2.0$) or a minor *regression*
($1.3 \to 1.2$) is breaking. If either side declares no contract the step
is not flagged by *this* obligation — a missing contract is the contracts
layer's concern (`contractsOk`), not a migration break.

**(4) Accounted store-ownership changes** (`unmigratedStoreOwnerIssues`).
For each store surviving in both architectures whose owner changes
($\mathrm{findOwner}(\mathrm{before.storeOwners}) = o_1$,
$\mathrm{findOwner}(\mathrm{after.storeOwners}) = o_2$, $o_1 \neq o_2$),
there must exist a migration record **in `after`** covering the move:

$$
\exists\, \mathrm{mig} \in \mathrm{after.migrations},\;
\mathrm{mig.fromComponent} = o_1 \wedge \mathrm{mig.toComponent} = o_2
\wedge \mathrm{mig.status} \in \{\mathtt{inProgress}, \mathtt{complete}\}.
$$

Otherwise: `unmigratedStoreOwnerChange store o1 o2`. Note the status
restriction: a merely `planned` (or `rolledBack`) record does **not**
cover the change — the migration must be underway or done *in the
architecture that already moved the ownership*. Ownership transfer is
data-plane surgery; the record is the audit that the surgery was planned
as a migration, not smuggled.

The reflections are `portStillRequiredIn_eq_true_iff`,
`mem_breakingPortRemovalIssues_iff`, `mem_breakingContractChangeIssues_iff`,
`mem_unmigratedStoreOwnerIssues_iff`, assembled into
`mem_safeMigrationStepIssues_iff` against `MigrationSafetyIssueSpec`, and
`safeMigrationStep_eq_true_iff : safeMigrationStep before after = true ↔
SafeMigrationStepSpec before after` where
`SafeMigrationStepSpec := ∀ issue, ¬ MigrationSafetyIssueSpec … issue`.

### 4.2 Plans: `safeMigrationPlan`

```lean
def safeMigrationPlan : List Architecture → Bool
  | [] => true
  | [A] => kernelOk A
  | A :: B :: rest => safeMigrationStep A B && safeMigrationPlan (B :: rest)
```

The recursion overlaps steps (the head of the tail is the previous step's
tail), an empty plan is vacuously safe, and a singleton plan is safe iff its
sole architecture is well-formed — matching the spec mirror
`SafeMigrationPlanSpec` (`[] ↦ True`, `[A] ↦ WellFormed A`,
`A :: B :: rest ↦ SafeMigrationStepSpec A B ∧ SafeMigrationPlanSpec (B ::
rest)`). As with chapter 09's graph specs, there is no single
`safeMigrationPlan = true ↔ SafeMigrationPlanSpec` theorem in the library;
the proved meta-theorem below is the safety consequence actually consumed,
and honesty about that boundary is preferable to implying a reflection that
was not proved.

### 4.3 Proof walkthrough: `safeMigrationPlan_all_wellFormed`

```lean
theorem safeMigrationPlan_all_wellFormed {steps : List Architecture}
    (h : safeMigrationPlan steps = true) :
    ∀ A ∈ steps, WellFormed A
```

**Every architecture in a safe plan is well-formed** — every prefix state is
deployable, which is the zero-downtime content of the discipline.

*Proof* (induction on `steps`, intro pattern `[ ] | X :: rest`):

* `[]`: membership is vacuous (`simp at hA`).
* `X :: rest` with `rest = []` (singleton): `h` unfolds
  (`simpa [safeMigrationPlan]`) to `kernelOk X = true`; membership forces
  $A = X$; `kernelOk_eq_true_iff` converts to `WellFormed A`.
* `X :: Y :: rest'`: unfold one step of the recursion and split with
  `Bool.and_eq_true`:
  $h_1 : \mathrm{safeMigrationStep}\ X\ Y = \top$ and
  $h_2 : \mathrm{safeMigrationPlan}\ (Y :: \mathrm{rest}') = \top$.
  For a member $A$: if $A = X$ (head), convert $h_1$ through
  `safeMigrationStep_eq_true_iff` to `SafeMigrationStepSpec X Y` and apply
  it to the issue `.beforeNotWellFormed`, whose spec clause is exactly
  `¬ WellFormed X` — by_cases on `WellFormed A` closes it. If $A \in Y ::
  \mathrm{rest}'$ (tail), the induction hypothesis applied to $h_2$ closes
  it.

The proof uses the *specification* layer for the head (extracting
well-formedness from "no issue, in particular not `beforeNotWellFormed`")
and the *executable* recursion for the tail — a tidy illustration of why
both layers exist. Note the theorem is one-directional in content:
well-formedness of every state does not by itself give step safety (port,
contract, and ownership obligations are additional), and the converse
packaging is the per-step `safeMigrationStep_eq_true_iff`.

### 4.4 Worked example: a minor-bump expand-and-contract

`Examples.Refinement` evolves the `orders.api.prov` contract (name
`orders-api`; client port pinned at $1.1$ throughout):

* `contractV12Architecture`: server contract $1.2$;
* `contractV13Architecture`: server contract $1.3$ — the *expand* step:
  $1.1 \le 1.3$ and majors equal ($1 = 1$), so
  `safeMigration_minorBump_step : safeMigrationStep contractV12
  contractV13 = true`;
* `contractFinalArchitecture`: $1.3$ again with `modelVersion := 2` — the
  *contract* step (old state retired, contract unchanged).

`safeMigration_twoStep_plan : safeMigrationPlan [V12, V13, Final] = true`
(`safeMigrationExamplePlan`).

Two unsafe variants isolate obligations (3) and (4):

* **Major jump** (`contractV20Architecture`, server $2.0$):
  `breakingContractChange "orders.api.prov" ∈ safeMigrationStepIssues V12
  V20` (`unsafeMajor_breakingContractChange_mem`) — major $1 \neq 2$ kills
  `contractsCompatible`, hence `unsafeMajor_safeMigrationStep_false`.
* **Unrecorded ownership swap** (`ownerSwappedArchitecture`):
  `orders.db` ownership moves `orders → web` (with writes/reads moved to
  match, so `dataSovereignty` still holds — the failure is *not* a kernel
  violation) but `after.migrations` has no covering record:
  `unmigratedStoreOwnerChange "orders.db" "orders" "web" ∈
  safeMigrationStepIssues …` (`unsafeOwnerSwap_unmigrated_mem`),
  `unsafeOwnerSwap_safeMigrationStep_false`. Adding
  `⟨mig-id, "orders", "web", .inProgress⟩` to `after.migrations` would
  cover obligation (4) — the record must live in the *after* architecture,
  because that is where the new ownership is already in force.

---

## 5. Summary

| layer | executable (`Bool`) | specification (`Prop`) | reflection / completeness |
|---|---|---|---|
| flow | `flowReachableWithin`, `ifcPolicyOk` | `FlowEdgeSpec`, `NonInterferenceSpec` | `connectorFlowStep_eq_true_iff`, `mem_flowReachableWithin_iff`, `ifcPolicyOk_eq_true_iff_nonInterference` (under `FlowEndpointsDeclared`) |
| declassifiers | `declassifierBlocksRank` | `DeclassifierBlocksSpec` | `declassifierBlocksRank_eq_true_iff` |
| protocols | `nonIdempotentAsync`, `hasSyncCycleFrom`, `protocolsOk` | `NonIdempotentAsyncSpec`, `HasSyncCycleSpec`, `ProtocolsOkSpec` | `nonIdempotentAsync_eq_true_iff`, `hasSyncCycleFrom_iff_cycle`, `protocolsOk_eq_true_iff_of_declared` |
| refinement | `refinementIssues`, `refines` | `RefinementIssueSpec`, `RefinesSpec` | `mem_refinementIssues_iff`, `refines_eq_true_iff`, `refines_preserves_write_sovereignty` |
| migration | `safeMigrationStepIssues`, `safeMigrationPlan` | `MigrationSafetyIssueSpec`, `SafeMigrationStepSpec` | `mem_safeMigrationStepIssues_iff`, `safeMigrationStep_eq_true_iff`, `safeMigrationPlan_all_wellFormed` |

The unifying moral is chapter 09's, now instantiated three more times:
specify propositionally over the declared finite structure, implement by
bounded search, prove them equal — and where the search is a reachability
search over a declared vertex set (flow walks, sync walks), prove the
horizon complete by walk shortening plus pigeonhole
([09-mathematical-foundations.md](09-mathematical-foundations.md) §4).
Refinement and migration add the relational twist the graph layers lack:
maps and steps between *different* architectures, with preservation stated
as emptiness of an issue list and consumed contrapositively.

These four layers themselves compose: signatures and attestation over the
evidence these checks consume are in
[11-cryptography-codegen-and-conformance.md](11-cryptography-codegen-and-conformance.md),
and an end-to-end build using the synthesizer appears in
[12-synthesizer-and-architecture-walkthrough.md](12-synthesizer-and-architecture-walkthrough.md).
For the kernel foundations, see [01-axioms.md](01-axioms.md) and
[09-mathematical-foundations.md](09-mathematical-foundations.md); for the
limits of every claim in this chapter, see
[03-soundness-and-limits.md](03-soundness-and-limits.md); for entry points,
[07-api-reference.md](07-api-reference.md).
