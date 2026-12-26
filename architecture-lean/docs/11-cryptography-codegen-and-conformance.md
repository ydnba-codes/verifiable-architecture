# Cryptography, Downward Compilation (`emit`), Extractors & Formal Conformance

A verified JSON diagram only produces reliable software if two things happen:

1. **Downward:** the verified model compiles directly into code boundaries, database permissions, network policies, and test harnesses—so architectural rules are enforced by compilers and infrastructure, not slide decks.
2. **Upward:** real code, manifests, and signed evidence flow back into the checker to prove the implementation hasn't drifted.

This chapter covers all four mechanisms that close that loop.

---

## 1. Pure Lean Cryptography (SHA-256 & HMAC-SHA256)

No external crypto C libraries are linked. Everything runs in pure, total Lean 4.

### 1.1 O(n) FIPS 180-4 SHA-256 (`Architecture/IO/Sha256.lean`)

`Sha256.lean` operates directly on `Array UInt8` (`bytes.data` is zero-copy from `ByteArray`) so every byte read is $O(1)$ and hashing is linear in input size.

One subtle `Nat` detail worth knowing: FIPS 180-4 pads a message of length $L$ with `0x80`, $z$ zero bytes, and the 64-bit big-endian bit length $8L$. Writing `(55 - L % 64) % 64` in `Nat` truncates to `0` whenever $L \bmod 64 \ge 56$! The implementation uses the truncation-safe formula:

$$z = (55 + 64 - (L \bmod 64)) \bmod 64$$

- **Kernel-checked structural facts:** `sha256K_size` (64 round constants), `sha256Pad_empty`, and `sha256Pad_abc` (`by decide`).
- **Runtime NIST FIPS 180-4 vectors:** `sha256VectorsOk` checks `""`, `"abc"`, the 56-byte two-block boundary message, and 64 `'a'` bytes on every run of `architecture-demo`, plus `check_schemas.py` cross-checks a >100 KB input against Python's `hashlib.sha256`.

### 1.2 RFC 2104 / 4231 HMAC-SHA256 Attestation (`Semantics/Attestation.lean`)

Under `--verified` (`requireCryptographicAttestation`), an assessment's `signature` is no longer just a checked-for-presence string—it is cryptographically verified against a declared `Attester`:

```mermaid
flowchart LR
    A["Assessment fields\n(scenario|verdict|source|version|\nrecordedAt|expiresAt|digest|commit|issuer)"]
    Pay["canonicalAssessmentPayload"]
    HMAC["HMAC-SHA256(key, payload)\n= H((K' ⊕ 0x5c) ∥ H((K' ⊕ 0x36) ∥ m))"]
    Cmp{"sig == expected?"}
    OK["Valid Attestation"]
    Fail["PolicyViolation:\nunverifiedAttestation"]

    A --> Pay --> HMAC --> Cmp
    Cmp -->|"yes"| OK
    Cmp -->|"no"| Fail
```

- **Signing via CLI:**
  ```bash
  architecture-check sign-evidence model.json --key "$SECRET" \
    --algorithm hmac-sha256 --output signed.json
  ```
  Two algorithms are built in: `hmac-sha256` (RFC 2104, verified against RFC 4231 Test Case 2 in `hmacSha256VectorsOk`) and `sha256-envelope`. Unknown algorithms fail closed (`false`).
- **Reflection proofs** (`Specs/Attestation.lean`): `attesterFor_eq_iff`, `assessmentSignatureValid_eq_true_iff`, `mem_unverifiedAttestationAssessments_iff`, and `attestationsOk_eq_true_iff`.
- **Trust boundary:** HMAC-SHA256 is symmetric—anyone holding the attester's shared key can sign. For asymmetric provenance (Ed25519 / Sigstore / Cosign), verify signatures in CI before passing evidence to `architecture-check`.

---

## 2. Gate-Enforced Downward Compilation (`emit`)

**Files:** `Architecture/Codegen/Emit.lean`, `CheckMain.lean`
**CLI:** `architecture-check emit FILE --as-of UNIX --out-dir DIR --target TARGET [--strict|--verified]`

`emit` is **gate-enforced**: the CLI runs `gateReport policy arch` first and **refuses to emit** (`"emitted": false`, exit `1`) if the model fails validation, alignment, or policy. In Lean, `emitChecked (ca : CheckedArchitecture)` accepts only a proof-carrying wrapper.

```mermaid
flowchart LR
    Model["architecture.json"] --> Gate{"gateReport P A\naccepted?"}
    Gate -->|"false (exit 1)"| Reject["Refuse to emit\n(emitted: false)"]
    Gate -->|"true (exit 0)"| Emit["Emit.lean"]

    Emit --> K8s["k8s/\nnetwork-policies.yaml\ndeployments.yaml"]
    Emit --> SQL["sql/\nstore-sovereignty.sql"]
    Emit --> TS["typescript/\nports/*.ts\narchitecture-boundaries.json"]
    Emit --> Rust["rust/\nCargo.toml\ncrates/*/src/ports.rs"]
    Emit --> OAPI["openapi/\n*.json (OpenAPI 3.1)"]
    Emit --> Test["tests/\nfitness-harness.json"]
```

### Model-to-Artifact Translation Map

| Model Relation | Emitted Artifact | What It Enforces in Reality |
|---|---|---|
| `connectors` + `trustZones` + `zoneGateways` | `k8s/network-policies.yaml` | Default-deny `NetworkPolicy` per component + ingress/egress allowlists **only** for declared connectors |
| `replicaPolicies` + `separationRequirements` + `componentArtifacts` | `k8s/deployments.yaml` | `spec.replicas`, `topologySpreadConstraints` (`minReplicas > 1`), `podAntiAffinity`, pinned image digests |
| `stores` + `storeOwners` + `writes` + `reads` | `sql/store-sovereignty.sql` | Per-component DB roles: `REVOKE ALL`, DML (`INSERT/UPDATE/DELETE`) **only** for `storeOwner`, `SELECT` for declared `reads` |
| `ports` + `portContracts` + `modules` + `layers` | `typescript/ports/<c>.ts`, `typescript/architecture-boundaries.json` | Typed provided/required interfaces, contract constants, and machine-readable layer-boundary rules |
| `components` + `ports` + `portContracts` | `rust/Cargo.toml`, `rust/crates/<c>/src/ports.rs` | Workspace crates and `pub trait` port definitions |
| `ports` (provided) + `portContracts` | `openapi/<port>.json` | OpenAPI 3.1.0 stubs carrying `info.x-arch-owner` and `info.x-arch-port` for lossless round-tripping |
| `goals` + `scenarios` + `fitnessFunctions` + `scenarioThresholds` | `tests/fitness-harness.json` | Executable threshold assertions and assessment templates |

Every emitted file is returned in the JSON manifest with its relative path and SHA-256 digest.

---

## 3. Deterministic Extractors (`tools/extractors/`)

Relying on an LLM to eyeball a repo into JSON invites silent omissions. `tools/extractors/` provides zero-dependency standard-library Python extractors that deterministically pull structural facts out of real repos:

| Extractor | Inputs Parsed | Facts Emitted |
|---|---|---|
| `extract_code.py` | Python (`ast`), TS/JS, Rust, Go + SQL DML & `@arch-*` annotations | `components`, `modules`, `moduleDependencies`, `stores`, `reads`, `writes`, `ports` |
| `extract_k8s.py` | Multi-doc Kubernetes YAML (`Deployment`, `StatefulSet`, `Namespace`) — pure-Python parser, no PyYAML | `components`, `deploymentUnits`, `placements`, `environments`, `failureDomains`, `replicaPolicies`, `componentArtifacts`, `RuntimeObservation[]` |
| `extract_openapi.py` | OpenAPI 3.x JSON/YAML | `ports` (honoring `x-arch-owner`/`x-arch-port`), `portContracts` (`major`/`minor` from `info.version`) |
| `extract_all.py` | Unified CLI merging all three | Strict-schema `extracted.json` + optional `observations.json` |

---

## 4. Formal Code-to-Architecture Conformance

**Files:** `Architecture/Semantics/Conformance.lean`, `Architecture/Specs/Conformance.lean`
**CLI:** `architecture-check check-conformance SPEC.json EXTRACTED.json`

Conformance checks that the extracted implementation never exceeds or contradicts the verified architecture spec (`extracted ⊆ spec` on structure, dependencies, data access, and contracts):

| `ConformanceIssue` | Caught Drift |
|---|---|
| `undeclaredComponent` | Code/K8s runs a service not in the architecture |
| `undeclaredModuleDependency` | Code imports across a forbidden or undeclared module edge |
| `undeclaredStoreWrite` | Code writes to a store it is not permitted to write |
| `undeclaredStoreRead` | Code reads an undeclared store |
| `undeclaredPort` | Service exposes or requires an undeclared port |
| `contractVersionDrift` | OpenAPI/port contract diverged from the declared `(name, major, minor)` |

### Sovereignty Preservation Meta-Theorem

```lean
theorem conforms_preserves_write_sovereignty (spec extracted : Architecture)
    (hsov : Holds .dataSovereignty spec)
    (hconf : conforms spec extracted = true) :
    ∀ w ∈ extracted.writes,
      w ∈ spec.writes ∧ findOwner spec.storeOwners w.store = some w.writer
```

If your specification satisfies `dataSovereignty` and the extracted codebase passes `check-conformance`, every database write discovered in code is mathematically guaranteed to obey single-writer ownership.

### The Lossless Round-Trip Loop

```mermaid
flowchart LR
    V["verified.json\n(--verified accepted)"]
    E["architecture-check emit\n--target all"]
    Out["k8s/ + sql/ + typescript/\nrust/ + openapi/ + tests/"]
    Ex["tools/extractors/extract_all.py"]
    Ext["extracted.json"]
    Conf["architecture-check check-conformance"]
    Pass["conforms: true (exit 0)"]

    V --> E --> Out --> Ex --> Ext --> Conf --> Pass
    V --> Conf
```

Because `Emit.lean` embeds `x-arch-owner` and `x-arch-port` in OpenAPI stubs and `extract_openapi.py` reads them back, an unmodified emitted workspace round-trips through extraction and conformance with zero false positives—so *any* subsequent conformance failure signals real developer or agent drift.

---

**Next:** See how the CEGIS constraint synthesizer constructs valid architectures from requirements and walk through a complete runnable session in [12-synthesizer-and-architecture-walkthrough.md](12-synthesizer-and-architecture-walkthrough.md).
