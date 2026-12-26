# Verifiable Architecture — Lean 4 Library

The pure Lean 4 library, standalone `architecture-check` CLI, closed JSON schemas, and verification suite. For installation and agent-skill setup, see the root [README](../README.md).

## Build & Verify

Toolchain is pinned in `lean-toolchain` to **Lean 4.37.1** with **zero external Lean dependencies**.

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build architecture-check
./scripts/verify.sh
```

Quick CLI checks against the reference fixtures:

```bash
lake exe architecture-check validate-architecture examples/verified_architecture.json --strict --as-of 100
lake exe architecture-check validate-trade examples/verified_trade_study.json --strict --as-of 100
lake exe architecture-check reconcile-architecture examples/verified_architecture.json examples/runtime_observations.json --strict --as-of 100
```

## Module Map & Metrics

```mermaid
flowchart TD
    K["Kernel/\nSyntax (47 fields) · Axioms (10)\nWitness · Consistency · Independence"]
    S["Semantics/ (19 modules)\nEvidence · Diagnostics · Validation · Modules · Contracts\nDeployment · Security · Quantitative · Governance · Runtime\nTradeoffs · Weighted · InformationFlow · Protocols\nRefinement · Conformance · Attestation · Policy"]
    Sp["Specs/ (17 modules)\nIndependent Prop Specs &\nReflection / Completeness Proofs"]
    C["Codegen/Emit.lean\nK8s · SQL · TS · Rust · OpenAPI · Tests"]
    IO["IO/\nJson.lean · Sha256.lean"]
    CLI["CheckMain.lean\n(architecture-check)"]
    Ex["Examples/\nWorked Witnesses & decide Tests"]

    K --> S --> Sp
    S --> C --> CLI
    S --> IO --> CLI
    K --> Ex
    S --> Ex
```

| Metric | Value |
|---|---|
| Lean toolchain / external deps | Lean `4.37.1` · **0** external packages (pure `Std`) |
| Lean files / `Architecture` modules | 53 files · 49 reachable modules |
| Machine-checked theorems | **637** (`0` `sorry`, `0` custom `axiom`, `0` `native_decide`) |
| Axiom-audited declarations | **132** (all within `{propext, Classical.choice, Quot.sound}`) |
| Schema & CLI contract assertions | **510** (`scripts/check_schemas.py`) |

```mermaid
xychart-beta
    title "Machine-Checked Theorems by Layer (637 total, 0 sorry)"
    x-axis ["Kernel", "Semantics", "Specs", "Examples", "IO/Codegen"]
    y-axis "Theorems" 0 --> 350
    bar [24, 219, 311, 77, 6]
```

## Embedding in Lean

```lean
import Architecture
open Architecture

#eval kernelOk Architecture.Examples.verifiedArchitecture
#eval (gateReport PolicyProfile.strict Architecture.Examples.Assurance.verifiedArchitecture).accepted
#eval analyzeTradeStudy Architecture.Examples.Assurance.variantStudy
```

Proof-carrying entry points `checkArchitecture` and `checkTradeStudy` return wrappers proving their validation problem list is empty. `emitChecked` compiles directly from a `CheckedArchitecture`.

## Documentation (6 Chapters)

1. [Getting Started & CLI Guide](docs/01-getting-started.md) — install, CLI commands, strict JSON, SARIF, and 5-minute walkthrough
2. [The Model & Kernel Math](docs/02-the-model-and-math.md) — 47-field carrier, 10 axioms, consistency/independence, `Bool ↔ Prop` reflection, walk-completeness proof
3. [Evidence, Trade-Offs & Policies](docs/03-evidence-tradeoffs-and-policies.md) — provenance, 3-valued goal logic, Pareto/interval trade studies, profiles, waivers, baselines
4. [Security, Protocols, Evolution & Cryptography](docs/04-security-protocols-and-evolution.md) — transitive DIFC, sync deadlock freedom, refinement, expand-contract migrations, SHA-256/HMAC
5. [The Verified Software Factory](docs/05-factory-codegen-extractors-synthesizer.md) — `emit`, extractors, conformance round-trip, runtime reconciliation, CSP/CEGIS synthesizer
6. [Soundness, API Reference & Extending](docs/06-soundness-api-and-extending.md) — TCB diagram, coverage matrix, complete Lean API map, contributor checklist
