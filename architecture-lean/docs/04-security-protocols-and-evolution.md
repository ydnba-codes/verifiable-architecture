# 4. Security, Protocols, Evolution & Cryptography

Ownership and 1-hop access rules catch obvious mistakes, but real production failures hide in multi-hop data leaks, non-idempotent retries, synchronous RPC deadlocks, broken service decompositions, unsafe rollouts, and forged evidence. This chapter covers the five formal layers built to catch them.

---

## 1. Transitive Information Flow Control (DIFC)

**Lean:** `Semantics/InformationFlow.lean`, `Specs/InformationFlow.lean`

Direct clearance checks (`Security.lean`) only inspect 1-hop store reads and writes. If `web` (`publicData`) cannot read `orders.db` (`confidentialData`), it can still call `orders` over a synchronous connector and get the exact same data back in the response.

### Lattice & Flow Rules

`DataClassification` is a 4-level total order:

```mermaid
flowchart LR
    P["publicData (0)"] --> I["internalData (1)"] --> C["confidentialData (2)"] --> R["restrictedData (3)"]
```

Data propagates along connector $k$ between client component $c(k)$ and server component $s(k)$:
- **`async`:** directed $c(k) \to s(k)$ (producer → consumer).
- **`sync`:** bidirectional $c(k) \leftrightarrow s(k)$ (request **and** response).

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

In `Examples.InformationFlow`, `web` has zero direct reads on `orders.db`, so 1-hop `securityPolicyOk` passes—yet `transitiveFlowViolations` catches `(orders.db, confidentialData, web, publicData)`.

### Explicit Declassifiers

A `Declassifier` on connector $k$ stops taint of rank $r$ (`declassifierBlocksRank`) **only when**:
1. `d.approver ∈ A.principals` (declared principal),
2. `A.asOf ≤ d.expiresAt` (unexpired at trusted time), and
3. `r ≤ d.maxSourceClassification.rank` and `d.targetClassification.rank < r` (actually downgrades rank $r$).

Using the walk-shortening pigeonhole proof ([Chapter 2](02-the-model-and-math.md)), `Specs/InformationFlow.lean` proves unbounded non-interference under declared endpoints (`FlowEndpointsDeclared`):

```lean
theorem ifcPolicyOk_eq_true_iff_nonInterference (A : Architecture)
    (hdecl : FlowEndpointsDeclared A) :
    ifcPolicyOk A = true ↔ NonInterferenceSpec A
```

No unblocked flow walk of *any* length $k \in \mathbb{N}$ can carry classified store data to a lower-clearance component.

---

## 2. Behavioral Protocols & Sync Deadlock Freedom

**Lean:** `Semantics/Protocols.lean`, `Specs/Protocols.lean`

`ConnectorProtocol` attaches `delivery ∈ {atMostOnce, atLeastOnce, exactlyOnce}`, `idempotent : Bool`, `ordered : Bool`, and optional `compensatingConnector : Option Id` to a connector. `protocolViolations` enforces three behavioral invariants:

1. **Idempotent at-least-once async (`nonIdempotentAtLeastOnce`):** any `async` connector with `.atLeastOnce` delivery and `idempotent = false` fails—message brokers *will* redeliver.
2. **Reverse-direction saga compensation (`invalidCompensationDirection`):** if forward connector $k$ goes $c_1 \to s_1$ and its compensator $comp$ goes $c_2 \to s_2$, then $c_2 = s_1 \land s_2 = c_1$.
3. **Synchronous call deadlock freedom (`syncDeadlockCycle`):** no directed cycle of `sync` connectors (`client → server`).

```mermaid
flowchart LR
    subgraph Saga["Valid Reverse Saga"]
        A1["checkout"] -->|"async: reserve-stock"| B1["inventory"]
        B1 -->|"compensator: release-stock"| A1
    end

    subgraph Deadlock["Rejected Sync Cycle"]
        W["web"] -->|"sync"| O["orders"]
        O -->|"sync"| P["payments"]
        P -->|"sync (DEADLOCK)"| W
    end
```

Under declared sync endpoints (`SyncEndpointsDeclared`), `Specs/Protocols.lean` proves bounded BFS catches *every* sync cycle of arbitrary length:

```lean
theorem hasSyncCycleFrom_iff_cycle (A : Architecture) (c : Id)
    (hdecl : SyncEndpointsDeclared A) (hc : c ∈ A.components) :
    hasSyncCycleFrom A c = true ↔ HasSyncCycleSpec A c
```

---

## 3. Compositional Refinement

**Lean:** `Semantics/Refinement.lean`, `Specs/Refinement.lean` · **CLI:** `check-refinement CONCRETE ABSTRACT MAP`

When splitting a logical service (`orders`) into concrete services (`orders-api`, `orders-worker`), a `RefinementMap` gives three partial homomorphisms `(componentMap, storeMap, unitMap)` from concrete IDs to abstract IDs.

```mermaid
flowchart TB
    subgraph Concrete["Concrete Architecture"]
        OA["orders-api"] -->|"writes"| SDB["orders-shard-1.db"]
        OW["orders-worker"] -->|"writes"| SDB
    end

    subgraph Abstract["Abstract Spec"]
        O["orders"] -->|"owns & writes"| ADB["orders.db"]
    end

    OA -.->|"componentMap"| O
    OW -.->|"componentMap"| O
    SDB -.->|"storeMap"| ADB
```

`refinementIssues` verifies that every concrete component, store, and unit maps to a declared abstract entity, every concrete placement maps to an abstract placement (`unreflectedPlacement`), and every concrete write respects abstract store ownership (`writeSovereigntyBroken`):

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

---

## 4. Expand-and-Contract Migration Safety

**Lean:** `Semantics/Refinement.lean`, `Specs/Refinement.lean` · **CLI:** `check-migration V1 V2 [V3 ...]`

Two individually valid architectures can still cause downtime if you jump directly from `v1` to `v2`. `safeMigrationStep before after` verifies every adjacent rollout transition:

```mermaid
flowchart LR
    V1["v1: orders-api 1.1\nowner(orders.db) = orders"]
    V2["v2 (Expand): orders-api 1.2\ncompatible minor bump\nmigration: inProgress"]
    V3["v3 (Contract): orders-api 1.2\nowner(orders.db) = orders-v2\nmigration: complete"]

    V1 -->|"safeMigrationStep OK"| V2 -->|"safeMigrationStep OK"| V3
```

| Migration Issue | What Triggered It |
|---|---|
| `beforeNotWellFormed` / `afterNotWellFormed` | Either step fails `kernelOk` |
| `breakingPortRemoval` | A provided port still targeted by a connector in `after` was dropped |
| `breakingContractChange` | Contract on a shared provided port changed `major` or regressed `minor` |
| `unmigratedStoreOwnerChange` | Store owner changed `o1 → o2` without an `.inProgress` or `.complete` `Migration` |

`safeMigrationPlan` checks every consecutive pair across a rollout sequence and guarantees every intermediate step stays kernel-valid (`safeMigrationPlan_all_wellFormed`).

---

## 5. Pure Lean Cryptography & Attestations

**Lean:** `IO/Sha256.lean`, `Semantics/Attestation.lean`, `Specs/Attestation.lean` · **CLI:** `sign-evidence`

All hashing and MAC verification run in pure, total Lean 4 with zero native crypto bindings:

- **O(n) FIPS 180-4 SHA-256 (`Sha256.lean`):** zero-copy `Array UInt8` indexing (`bytes.data`), `Nat`-truncation-safe padding $z = (55 + 64 - (L \bmod 64)) \bmod 64$, kernel-proved structural facts (`sha256K_size`, `sha256Pad_empty`, `sha256Pad_abc`), and runtime NIST vectors (empty, `"abc"`, 56-byte two-block boundary, 64 `'a'` bytes) verified in `Main.lean` plus >100 KB `hashlib` cross-check in `check_schemas.py`.
- **RFC 2104 / 4231 HMAC-SHA256 (`Attestation.lean`):** under `--verified` (`requireCryptographicAttestation`), every assessment's `signature` is verified against a declared `Attester` over its canonical pipe-delimited payload:

```mermaid
flowchart LR
    A["Assessment fields\n(scenario|verdict|source|version|\nrecordedAt|expiresAt|digest|commit|issuer)"]
    Pay["canonicalAssessmentPayload"]
    MAC["HMAC-SHA256(key, payload)\n= H((K' xor 0x5c) || H((K' xor 0x36) || m))"]
    Eq{"sig == expected?"}
    OK["Valid Attestation"]
    Bad["PolicyViolation:\nunverifiedAttestation"]

    A --> Pay --> MAC --> Eq
    Eq -->|"yes"| OK
    Eq -->|"no"| Bad
```

Both `hmac-sha256` (RFC 4231 Test Case 2 verified in `hmacSha256VectorsOk`) and `sha256-envelope` are supported; unknown algorithms fail closed. Reflection theorems (`assessmentSignatureValid_eq_true_iff`, `attestationsOk_eq_true_iff`) tie the checker to `Specs/Attestation.lean`.

> **Trust note:** HMAC-SHA256 is symmetric—any holder of the shared key can sign. For asymmetric signatures (Ed25519 / Sigstore / Cosign), verify signatures in CI before invoking the gate.

---

**Previous:** [3. Evidence, Trade-Offs & Policies](03-evidence-tradeoffs-and-policies.md) · **Next:** [5. Factory: Codegen, Extractors & Synthesizer](05-factory-codegen-extractors-synthesizer.md)
