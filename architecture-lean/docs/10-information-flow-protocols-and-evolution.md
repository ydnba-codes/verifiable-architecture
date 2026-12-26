# Information Flow, Behavioral Protocols, Refinement & Safe Evolution

Static ownership checks catch messy diagrams, but real production outages come from **multi-hop data leaks**, **non-idempotent retries and sync deadlocks**, **broken decompositions**, and **unsafe rollouts**. This chapter explains the four formal layers that close those gaps—and the exact Lean theorems behind them.

---

## 1. Transitive Information Flow Control (DIFC)

**Files:** `Architecture/Semantics/InformationFlow.lean`, `Architecture/Specs/InformationFlow.lean`

Direct access checks (`Security.lean`) only inspect 1-hop store reads and writes. If `web` (clearance `publicData`) cannot read `orders.db` (`confidentialData`), it can still get the exact same data by calling `orders` over a synchronous connector while `orders` reads `orders.db`.

### The Classification Lattice

`DataClassification` forms a 4-point linear order mapped to `Nat` ranks:

```mermaid
flowchart LR
    P["publicData (0)"] --> I["internalData (1)"] --> C["confidentialData (2)"] --> R["restrictedData (3)"]
```

### Asymmetric `async` vs. Bidirectional `sync` Flow

Data flows along connector $k$ between client component $c(k)$ and server component $s(k)$:

- **`async` connector:** flows one way, $c(k) \to s(k)$ (producer to consumer).
- **`sync` connector:** flows **both ways**, $c(k) \leftrightarrow s(k)$ (request *and* response).

```mermaid
flowchart LR
    DB[("orders.db\nconfidentialData (2)")]
    O["orders\nclearance: confidential (2)"]
    M["mid\nclearance: confidential (2)"]
    W["web\nclearance: public (0)"]

    DB -->|"read"| O
    O <-->|"sync (unblocked)"| M
    M <-->|"sync (LEAK unless declassified)"| W

    style DB fill:#7f1d1d,color:#fff
    style W fill:#1e3a8a,color:#fff
```

In the example above (`Examples.InformationFlow`), `web` has **zero** direct reads on `orders.db`, so `securityPolicyOk` passes—yet `transitiveFlowViolations` catches the 2-hop leak `(orders.db, confidentialData, web, publicData)`.

### Gating Leaks with Explicit Declassifiers

A `Declassifier` on connector $k$ blocks taint of rank $r$ (`declassifierBlocksRank`) **only when all four conditions hold**:

1. `d.connector = k`
2. `d.approver ∈ A.principals` (declared accountable principal)
3. `A.asOf ≤ d.expiresAt` (unexpired at trusted verification time)
4. `r ≤ d.maxSourceClassification.rank` **and** `d.targetClassification.rank < r` (actually downgrades rank $r$)

If the declassifier expires (`asOf > expiresAt`), the leak immediately resurfaces and `--verified` rejects the model.

### Unbounded Non-Interference Theorem

`transitiveFlowViolations` runs bounded BFS (`flowReachableWithin`) up to `A.components.length + 1` steps from every reader of every classified store. Using the walk-shortening pigeonhole proof ([Chapter 09](09-mathematical-foundations.md)), `Specs/InformationFlow.lean` proves:

```lean
theorem ifcPolicyOk_eq_true_iff_nonInterference (A : Architecture)
    (hdecl : FlowEndpointsDeclared A) :
    ifcPolicyOk A = true ↔ NonInterferenceSpec A
```

**Meaning:** Whenever all connector endpoints and readers are declared components, `ifcPolicyOk A = true` guarantees that **no unblocked flow path of any length $k \in \mathbb{N}$** carries classified store data to a component with lower clearance.

---

## 2. Behavioral Protocols & Sync Deadlock Freedom

**Files:** `Architecture/Semantics/Protocols.lean`, `Architecture/Specs/Protocols.lean`

Marking a connector `sync` or `async` isn't enough when retries duplicate writes or mutual RPC calls lock up under load. `ConnectorProtocol` attaches delivery semantics (`atMostOnce`, `atLeastOnce`, `exactlyOnce`), `idempotent : Bool`, `ordered : Bool`, and an optional `compensatingConnector : Option Id`.

`protocolViolations` enforces three behavioral invariants:

### 2.1 At-Least-Once Async Idempotency

On an `async` connector with `.atLeastOnce` delivery, message brokers *will* redeliver. If `idempotent = false`, the checker emits `.nonIdempotentAtLeastOnce connector`.

### 2.2 Reverse-Direction Saga Compensation

When a protocol declares `compensatingConnector = some comp`, `compensationReversesEndpoints` checks that the compensator actually reverses client and server components:

```mermaid
flowchart LR
    subgraph Valid["Valid Saga Pair"]
        A1["checkout"] -->|"async: reserve-stock"| B1["inventory"]
        B1 -->|"compensator: release-stock"| A1
    end

    subgraph Invalid["Invalid: Same Direction"]
        A2["checkout"] -->|"async: reserve-stock"| B2["inventory"]
        A2 -.->|"WRONG: same direction"| B2
    end
```

Formally: if forward connector $k$ goes $c_1 \to s_1$ and compensator $comp$ goes $c_2 \to s_2$, then $c_2 = s_1 \land s_2 = c_1$. Otherwise `.invalidCompensationDirection` is emitted.

### 2.3 Synchronous Call-Graph Deadlock Freedom

Mutual synchronous RPC cycles (`A → B → C → A`) cause thread-pool exhaustion and distributed deadlocks. `syncDeadlockComponents` runs bounded BFS over `sync` connectors (`client → server`) up to `A.components.length + 1` steps.

```mermaid
flowchart LR
    W["web"] -->|"sync"| O["orders"]
    O -->|"sync"| P["payments"]
    P -->|"sync (CYCLE!)"| W
```

`Specs/Protocols.lean` proves unbounded completeness under declared endpoints (`SyncEndpointsDeclared`):

```lean
theorem hasSyncCycleFrom_iff_cycle (A : Architecture) (c : Id)
    (hdecl : SyncEndpointsDeclared A) (hc : c ∈ A.components) :
    hasSyncCycleFrom A c = true ↔ HasSyncCycleSpec A c

theorem protocolsOk_eq_true_iff_of_declared (A : Architecture)
    (hdecl : SyncEndpointsDeclared A) :
    protocolsOk A = true ↔ ... -- no non-idempotent async, no bad compensator, no sync cycle of any length
```

---

## 3. Compositional Refinement

**Files:** `Architecture/Semantics/Refinement.lean`, `Architecture/Specs/Refinement.lean`
**CLI:** `architecture-check check-refinement CONCRETE.json ABSTRACT.json MAP.json`

When you decompose a high-level service (say `orders`) into concrete microservices (`orders-api` and `orders-worker`), how do you prove the split didn't silently violate the abstract architecture's ownership or deployment rules?

A `RefinementMap` defines three partial homomorphisms from concrete IDs to abstract IDs:
- `componentMap` ($f_C : C_{\text{conc}} \rightharpoonup C_{\text{abs}}$)
- `storeMap` ($f_S : St_{\text{conc}} \rightharpoonup St_{\text{abs}}$)
- `unitMap` ($f_U : U_{\text{conc}} \rightharpoonup U_{\text{abs}}$)

```mermaid
flowchart TB
    subgraph Concrete["Concrete Architecture (Decomposed)"]
        OA["orders-api"] -->|"writes"| ODB["orders-shard-1.db"]
        OW["orders-worker"] -->|"writes"| ODB
    end

    subgraph Abstract["Abstract Architecture (Verified Spec)"]
        O["orders"] -->|"owns & writes"| ADB["orders.db"]
    end

    OA -.->|"f_C"| O
    OW -.->|"f_C"| O
    ODB -.->|"f_S"| ADB
```

`refinementIssues` checks 8 conditions:
1. Every concrete component, store, and unit is mapped and targets a declared abstract entity (6 issue variants).
2. Every concrete write $(w, s)$ maps to $(f_C(w), f_S(s))$ where $f_C(w)$ is the **abstract owner** of $f_S(s)$ (`writeSovereigntyBroken`).
3. Every concrete placement $(c, u)$ maps to a declared placement $(f_C(c), f_U(u))$ in `abstract.placements` (`unreflectedPlacement`).

### Sovereignty Preservation Meta-Theorem

```lean
theorem refines_preserves_write_sovereignty
    (concrete abstract : Architecture) (m : RefinementMap)
    (href : refines concrete abstract m = true) :
    ∀ w ∈ concrete.writes,
      ∃ aw as_,
        lookupMapping m.componentMap w.writer = some aw ∧
        lookupMapping m.storeMap w.store = some as_ ∧
        findOwner abstract.storeOwners as_ = some aw
```

Any concrete architecture passing `check-refinement` is guaranteed to respect the abstract specification's single-writer data sovereignty.

---

## 4. Expand-and-Contract Migration Safety

**Files:** `Architecture/Semantics/Refinement.lean`, `Architecture/Specs/Refinement.lean`
**CLI:** `architecture-check check-migration v1.json v2.json [v3.json ...]`

Even if both $A_1$ and $A_2$ are individually valid, jumping straight from $A_1$ to $A_2$ can drop live clients or corrupt in-flight writes. `safeMigrationStep before after` verifies each consecutive rollout transition $A_i \to A_{i+1}$:

```mermaid
flowchart LR
    V1["v1: orders-api 1.1\nowner(orders.db) = orders"]
    V2["v2 (Expand): orders-api 1.2\nminor bump compatible\nmigration: inProgress"]
    V3["v3 (Contract): orders-api 1.2\nowner(orders.db) = orders-v2\nmigration: complete"]

    V1 -->|"safeMigrationStep ✓"| V2 -->|"safeMigrationStep ✓"| V3
```

What each step enforces (`safeMigrationStepIssues`):

| Issue | Trigger | Why It Breaks Zero-Downtime Rollouts |
|---|---|---|
| `beforeNotWellFormed` / `afterNotWellFormed` | `!kernelOk` on either step | Rollout passes through an invalid state |
| `breakingPortRemoval` | Provided port in `before` is still targeted by a connector in `after`, but removed from `after.ports` | Live callers lose their server endpoint |
| `breakingContractChange` | Contract on a shared provided port fails `contractsCompatible cBefore cAfter` (major changed or minor regressed) | Existing clients fail wire compatibility |
| `unmigratedStoreOwnerChange` | Store owner changes `o1 → o2` without an `.inProgress` or `.complete` `Migration` from `o1` to `o2` | Unmanaged split-brain ownership transfer |

For a multi-step rollout `steps : List Architecture`, `safeMigrationPlan` checks every adjacent pair and guarantees every intermediate state stays kernel-valid:

```lean
theorem safeMigrationPlan_all_wellFormed (steps : List Architecture)
    (h : safeMigrationPlan steps = true) :
    ∀ A ∈ steps, WellFormed A
```

---

## 5. How `--verified` Ties Everything Together

| Policy Profile | Includes |
|---|---|
| `--minimal` | Kernel + structural validation + goal alignment |
| `--standard` | `+` owner principals, decision records/links, module layers/cycles, waiver/retirement hygiene |
| `--strict` | `+` contracts, self-connectors, cross-owner reads, replicas/separation/domains, 1-hop security, thresholds, coverage, evidence expiry & binding |
| **`--verified`** | **`+` transitive IFC (`requireInformationFlow`), behavioral protocols & sync deadlocks (`requireProtocolSafety`), cryptographic attestation (`requireCryptographicAttestation`)** |

All three new flags default to `false` so existing `--minimal`/`--standard`/`--strict` workflows keep working unchanged, or you can enable any individual flag in a custom `--policy` file.

---

**Next:** See how cryptographic attestations, downward code/IaC compilation (`emit`), and code-to-architecture conformance close the loop in [11-cryptography-codegen-and-conformance.md](11-cryptography-codegen-and-conformance.md).
