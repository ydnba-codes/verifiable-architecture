# 5. Extractors, Conformance, Reconciliation & Synthesizer

Verifying an architecture model in isolation is only half the problem—the model still has to stay connected to real repositories and live deployments. This chapter covers the tools that keep models and systems aligned, and is explicit about what this repository deliberately does **not** try to do (code generation or formal verification of implementation code).

---

## 1. Deterministic Extractors (`tools/extractors/`)

Hand-transcribing an existing codebase into JSON invites silent omissions. `tools/extractors/` provides zero-dependency standard-library Python extractors that pull structural facts deterministically from source trees, manifests, and API specs:

| Tool | Inputs | Extracted Facts |
|---|---|---|
| `extract_code.py` | Python (`ast`), TS/JS, Rust, Go + SQL DML & `@arch-*` annotations | `components`, `modules`, `moduleDependencies`, `stores`, `reads`, `writes`, `ports` |
| `extract_k8s.py` | Multi-doc Kubernetes YAML (`Deployment`, `StatefulSet`, `Namespace`) via pure-Python parser | `components`, `deploymentUnits`, `placements`, `environments`, `failureDomains`, `replicaPolicies`, `componentArtifacts`, `RuntimeObservation[]` |
| `extract_openapi.py` | OpenAPI 3.x JSON/YAML (supports optional `x-arch-owner` & `x-arch-port`) | `ports`, `portContracts` |
| `extract_all.py` | Unified CLI merging all three | Strict-schema `extracted.json` + optional `observations.json` |

---

## 2. Formal Code-to-Architecture Conformance

**Lean:** `Semantics/Conformance.lean`, `Specs/Conformance.lean` · **CLI:** `check-conformance SPEC EXTRACTED`

Conformance checks that extracted facts never exceed or contradict the verified specification (`undeclaredComponent`, `undeclaredModuleDependency`, `undeclaredStoreWrite`, `undeclaredStoreRead`, `undeclaredPort`, `contractVersionDrift`).

```mermaid
flowchart LR
    Repo["Repository\n(code, manifests, OpenAPI)"] --> Ex["tools/extractors/extract_all.py"]
    Ex --> Ext["extracted.json"]
    Spec["architecture.json\n(verified spec)"] --> Conf["architecture-check\ncheck-conformance"]
    Ext --> Conf
    Conf --> Res{"conforms?"}
    Res -->|"yes (exit 0)"| OK["No undeclared components,\nimports, writes, or contract drift"]
    Res -->|"no (exit 1)"| Drift["Structured ConformanceIssue list"]
```

### Sovereignty Preservation Meta-Theorem

```lean
theorem conforms_preserves_write_sovereignty (spec extracted : Architecture)
    (hsov : Holds .dataSovereignty spec)
    (hconf : conforms spec extracted = true) :
    ∀ w ∈ extracted.writes,
      w ∈ spec.writes ∧ findOwner spec.storeOwners w.store = some w.writer
```

If your specification satisfies `dataSovereignty` and the extracted facts pass `check-conformance`, every database write discovered by the extractor obeys single-writer ownership.

---

## 3. Runtime Reconciliation

**Lean:** `Semantics/Runtime.lean`, `Specs/Runtime.lean` · **CLI:** `reconcile-architecture ARCH OBS --as-of T --max-observation-age 3600`

Each `RuntimeObservation` carries `(component, unit, artifactVersion)` plus optional `environment`, `collectedAt`, `source`, and `digest`. Reconciliation compares live telemetry against the model and requires the selected policy gate to pass at the same time (`clean = gateAccepted && issues.isEmpty`):

- **Topology drift:** `unknownComponent`, `unknownUnit`, `unplacedObservation`, `missingPlacement`, `missingComponent`
- **Artifact & environment drift:** `versionMismatch`, `digestMismatch`, `environmentMismatch`
- **Telemetry integrity:** `duplicateObservation`, `conflictingObservation`, `missingObservationSource`, `missingObservationTimestamp`, `futureObservation`, `staleObservation`

---

## 4. CSP & CEGIS Constraint Synthesizer (`tools/synthesizer/`)

Instead of hand-editing placements and gateways, feed compact requirements into `tools/synthesizer/synthesize.py`:

- **Placement CSP:** assigns each component $c$ a unit subset $X_c \subseteq U$ with $|X_c| = \max(1, r_c)$ spanning $\ge r_c$ distinct failure domains while enforcing every `differentUnits` ($X_a \cap X_b = \varnothing$) and `differentDomains` ($\mathrm{dom}(X_a) \cap \mathrm{dom}(X_b) = \varnothing$) constraint.
- **Trust monotonicity:** rejects any cross-zone connector where $\tau(\text{zone}(c)) > \tau(\text{zone}(s))$ up front as UNSAT (`trust-downgrade`), and auto-synthesizes approved gateways for legal cross-zone edges.
- **UNSAT conflict reporting:** pinpoints *which* constraint failed (`insufficient-failure-domains`, `separation-conflict`, `trust-downgrade`).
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

## 5. Deliberate Limit: No Code Generation or Verified Implementation

This repository **does not generate application code or infrastructure manifests** from an architecture model. Real software teams span too many programming languages, frameworks, databases, and deployment platforms for a hardcoded generator to be anything other than brittle scaffolding.

**Practical mitigation:** keep the `verifiable-architecture` agent skill active *while developing the code itself*. That way your coding agent checks new components, module dependencies, store accesses, contracts, and deployments against the verified architecture model (and runs `check-conformance`, `check-migration`, and `reconcile-architecture` as code evolves).

**No formal guarantee on written code:** using the skill during development helps keep implementation aligned with the declared architecture, **not** formally verified. Proving that arbitrary hand-written or agent-written implementation code refines a formal architectural specification is an active research area far broader than what this repository can offer.

---

**Previous:** [4. Security, Protocols, Evolution & Crypto](04-security-protocols-and-evolution.md) · **Next:** [6. Soundness, API Reference & Extending](06-soundness-api-and-extending.md)
