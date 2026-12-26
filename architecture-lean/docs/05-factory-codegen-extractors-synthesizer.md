# 5. The Verified Software Factory: Codegen, Extractors & Synthesizer

A checked JSON file only improves software quality when it drives real code and infrastructure—and when real code, manifests, and telemetry are checked back against the model. This chapter covers the four components that close that loop.

---

## 1. Gate-Enforced Downward Compilation (`emit`)

**Lean:** `Architecture/Codegen/Emit.lean` · **CLI:** `architecture-check emit FILE --as-of T --out-dir DIR --target TARGET`

`emit` refuses to generate code from an invalid architecture. The CLI runs `gateReport policy arch` first and exits `1` with `"emitted": false` if rejected; in Lean, `emitChecked (ca : CheckedArchitecture)` accepts only a proof-carrying wrapper.

```mermaid
flowchart LR
    Model["architecture.json"] --> Gate{"gateReport P A\naccepted?"}
    Gate -->|"false (exit 1)"| Stop["Refuse to emit\n(emitted: false)"]
    Gate -->|"true (exit 0)"| Emit["Codegen/Emit.lean"]

    Emit --> K8s["k8s/\nnetwork-policies.yaml\ndeployments.yaml"]
    Emit --> SQL["sql/\nstore-sovereignty.sql"]
    Emit --> TS["typescript/\nports/*.ts\narchitecture-boundaries.json"]
    Emit --> Rust["rust/\nCargo.toml\ncrates/*/src/ports.rs"]
    Emit --> OAPI["openapi/\n*.json (OpenAPI 3.1)"]
    Emit --> Tests["tests/\nfitness-harness.json"]
```

| Model Relation | Emitted Artifact | What It Enforces |
|---|---|---|
| `connectors` + `trustZones` + `zoneGateways` | `k8s/network-policies.yaml` | Default-deny `NetworkPolicy` per component + ingress/egress allowlists only for declared connectors |
| `replicaPolicies` + `separationRequirements` + `componentArtifacts` | `k8s/deployments.yaml` | `spec.replicas`, `topologySpreadConstraints` (`minReplicas > 1`), `podAntiAffinity`, pinned image digests |
| `stores` + `storeOwners` + `writes` + `reads` | `sql/store-sovereignty.sql` | Per-component DB roles: `REVOKE ALL`, owner-only `INSERT/UPDATE/DELETE`, read-only `SELECT` for declared readers |
| `ports` + `portContracts` + `modules` + `layers` | `typescript/ports/<c>.ts`, `typescript/architecture-boundaries.json` | Typed provided/required interfaces, contract constants, and layer-boundary manifest |
| `components` + `ports` + `portContracts` | `rust/Cargo.toml`, `rust/crates/<c>/src/ports.rs` | Workspace crates and `pub trait` port definitions |
| `ports` (provided) + `portContracts` | `openapi/<port>.json` | OpenAPI 3.1.0 stubs carrying `info.x-arch-owner` & `info.x-arch-port` for lossless round-tripping |
| `goals` + `scenarios` + `fitnessFunctions` + `scenarioThresholds` | `tests/fitness-harness.json` | Executable threshold specs and assessment templates |

---

## 2. Deterministic Extractors (`tools/extractors/`)

Zero-dependency standard-library Python extractors pull structural facts directly from source repos, Kubernetes manifests, and OpenAPI specs—no LLM guesswork required:

| Tool | Inputs | Extracted Facts |
|---|---|---|
| `extract_code.py` | Python (`ast`), TS/JS, Rust, Go + SQL DML & `@arch-*` annotations | `components`, `modules`, `moduleDependencies`, `stores`, `reads`, `writes`, `ports` |
| `extract_k8s.py` | Multi-doc Kubernetes YAML (`Deployment`, `StatefulSet`, `Namespace`) via pure-Python parser | `components`, `deploymentUnits`, `placements`, `environments`, `failureDomains`, `replicaPolicies`, `componentArtifacts`, `RuntimeObservation[]` |
| `extract_openapi.py` | OpenAPI 3.x JSON/YAML (honors `x-arch-owner` & `x-arch-port`) | `ports`, `portContracts` |
| `extract_all.py` | Unified CLI merging all three | Strict-schema `extracted.json` + optional `observations.json` |

---

## 3. Formal Code-to-Architecture Conformance

**Lean:** `Semantics/Conformance.lean`, `Specs/Conformance.lean` · **CLI:** `check-conformance SPEC EXTRACTED`

Conformance checks that extracted reality never exceeds or contradicts the verified spec (`undeclaredComponent`, `undeclaredModuleDependency`, `undeclaredStoreWrite`, `undeclaredStoreRead`, `undeclaredPort`, `contractVersionDrift`).

```lean
theorem conforms_preserves_write_sovereignty (spec extracted : Architecture)
    (hsov : Holds .dataSovereignty spec)
    (hconf : conforms spec extracted = true) :
    ∀ w ∈ extracted.writes,
      w ∈ spec.writes ∧ findOwner spec.storeOwners w.store = some w.writer
```

If your spec obeys `dataSovereignty` and the extracted codebase passes `check-conformance`, every database write found in code obeys single-writer ownership.

```mermaid
flowchart LR
    V["verified.json"] --> E["emit --target all"]
    E --> Files["k8s + sql + ts + rust\n+ openapi + tests"]
    Files --> Ex["extract_all.py"]
    Ex --> Ext["extracted.json"]
    Ext --> Conf["check-conformance"]
    V --> Conf
    Conf --> OK["conforms: true (exit 0)"]
```

An untouched emitted workspace round-trips with zero issues—so any future failure flags real drift introduced by a developer or coding agent.

---

## 4. Runtime Reconciliation

**Lean:** `Semantics/Runtime.lean`, `Specs/Runtime.lean` · **CLI:** `reconcile-architecture ARCH OBS --as-of T --max-observation-age 3600`

Each `RuntimeObservation` carries `(component, unit, artifactVersion)` plus optional `environment`, `collectedAt`, `source`, and `digest`. Reconciliation compares live telemetry against the model and requires the selected policy gate to pass at the same time (`clean = gateAccepted && issues.isEmpty`):

- **Topology drift:** `unknownComponent`, `unknownUnit`, `unplacedObservation`, `missingPlacement`, `missingComponent`
- **Artifact & environment drift:** `versionMismatch`, `digestMismatch`, `environmentMismatch`
- **Telemetry integrity:** `duplicateObservation`, `conflictingObservation`, `missingObservationSource`, `missingObservationTimestamp`, `futureObservation`, `staleObservation`

---

## 5. CSP & CEGIS Constraint Synthesizer (`tools/synthesizer/`)

Instead of hand-editing placements and gateways, feed compact requirements into `tools/synthesizer/synthesize.py`:

- **Placement CSP:** assigns each component $c$ a unit subset $X_c \subseteq U$ with $|X_c| = \max(1, r_c)$ spanning $\ge r_c$ distinct failure domains while enforcing every `differentUnits` ($X_a \cap X_b = \varnothing$) and `differentDomains` ($\mathrm{dom}(X_a) \cap \mathrm{dom}(X_b) = \varnothing$) constraint.
- **Trust monotonicity:** rejects any cross-zone connector where $\tau(\text{zone}(c)) > \tau(\text{zone}(s))$ up front as UNSAT (`trust-downgrade`), and auto-synthesizes approved gateways for legal cross-zone edges.
- **UNSAT conflict reporting:** tells you *which* constraint failed (`insufficient-failure-domains`, `separation-conflict`, `trust-downgrade`).
- **Pareto & robust interval ranking:** ranks optional `DesignOption`s by both strict Pareto dominance and weighted interval utility.

```mermaid
flowchart TD
    Req["Compact Requirements JSON"] --> CheckTrust["Normalize & Check Trust Monotonicity"]
    CheckTrust -->|"trust downgrade"| Unsat["Structured UNSAT Diagnosis (exit 1)"]
    CheckTrust --> CSP["Backtracking Placement CSP Solver"]
    CSP -->|"unsatisfiable"| Unsat
    CSP --> Build["Generate Strict Architecture JSON"]
    Build --> Oracle["Run architecture-check --strict"]
    Oracle -->|"accepted = true"| Done["Verified Architecture JSON (exit 0)"]
    Oracle -->|"rejected"| Repair["Parse Violations & Repair\n(up to --max-iters)"]
    Repair --> Oracle
```

---

**Previous:** [4. Security, Protocols, Evolution & Crypto](04-security-protocols-and-evolution.md) · **Next:** [6. Soundness, API Reference & Extending](06-soundness-api-and-extending.md)
