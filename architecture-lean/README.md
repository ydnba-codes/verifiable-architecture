# Verifiable Architecture: Lean Library

This folder contains the Lean 4 library, the command-line checker, the JSON schemas, and the tests. The root [README](../README.md) explains how to use the agent skill and the released binary. This page is for working with the library itself or embedding it in Lean.

## The idea in one page

A software architecture is hard to check with a compiler because it lives in diagrams, documents, and conventions. This library gives the description a precise shape. An `Architecture` is a record of finite lists: components and owners, ports and connectors, stores and access edges, deployment units and placements, goals and evidence, decisions, and optional metadata for modules, contracts, deployment domains, security, thresholds, governance, trade studies, declassifiers, connector protocols, and attesters.

Given that record, most questions become small computations. Does every component have an owner? Does each connector join a required port to a provided port? Is each store written only by its owner? Does every goal have a measurable scenario and a recorded assessment? Is the assessment fresh at the time of the gate? Is a connector allowed to cross a trust-zone boundary? Are two design options in a trade study mutually exclusive?

The library answers those questions with total Lean functions. Every semantic layer is connected to declarative propositions by reflection or soundness theorems, and the independent `Architecture.Specs` modules cover evidence, contracts, quantitative checks, governance, deployment, security, weighted analysis, runtime reconciliation, module policy, validation problems, trade-study problems, policy violations, waivers, and gate acceptance. The proof boundary is explained in [Soundness and Limits](docs/03-soundness-and-limits.md).

## Build and run

The toolchain is pinned in `lean-toolchain` to Lean 4.37.1. If you do not have Lean installed, install elan, then run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build architecture-check
./.lake/build/bin/architecture-check --version
```

Run the full verification suite with:

```bash
./scripts/verify.sh
```

The script checks proof shortcuts, extension invariants, documentation links, the Lean build, the axiom audit, the demo, the schema and CLI contract tests, and a few smoke tests. You can also run `lake exe architecture-demo` to see diagnostics and gate results for the example models.

## Try the checker

The CLI gate commands are `validate-architecture`, `validate-trade`, and `reconcile-architecture`. Every one of them takes a trusted time with `--as-of`. The CLI replaces the model's `asOf` field with that value before checking evidence freshness. The `--verified` preset adds transitive information-flow, protocol, and cryptographic attestation checks.

Further commands cover the wider workflow: `emit` compiles a gate-accepted model downward into Kubernetes, SQL RBAC, TypeScript/Rust ports, OpenAPI 3.1 stubs, and fitness harnesses; `check-conformance` checks extracted facts against a spec; `check-refinement` checks write-sovereignty preservation; `check-migration` checks expand-contract migration plans; `sign-evidence` signs assessments with `hmac-sha256` or `sha256-envelope`; and `explain` now supports `--list`.

```bash
lake exe architecture-check validate-architecture examples/verified_architecture.json --strict --as-of 100
lake exe architecture-check validate-trade examples/verified_trade_study.json --strict --as-of 100
lake exe architecture-check reconcile-architecture examples/verified_architecture.json examples/runtime_observations.json --strict --as-of 100
```

The helper command `init` writes a starter model. `show-policy` prints a resolved policy profile, and `explain CODE` prints a short remediation note for common violation codes (`explain --list` lists all supported codes). The full command reference, exit codes, JSON envelopes, and output formats are in [JSON, CLI, and Policy](docs/06-json-cli-policy.md).

At the repository root, zero-dependency tools wrap the checker: `tools/extractors/extract_all.py` extracts code (Python/TS/Rust/Go), SQL/annotations, Kubernetes YAML, and OpenAPI 3.x into a model, and `tools/synthesizer/synthesize.py` synthesizes placements and gateways with a Pareto frontier and a CEGIS loop against `architecture-check`.

## Use the Lean API

Import the root module to get the model, semantics, JSON codecs, and examples.

```lean
import Architecture

open Architecture

-- Run a check on the reference model.
#eval kernelOk Architecture.Examples.verifiedArchitecture
#eval diagnosticIssues Architecture.Examples.verifiedArchitecture

-- Run the strict policy gate.
#eval (gateReport PolicyProfile.strict
  Architecture.Examples.Assurance.verifiedArchitecture).accepted

-- Validate a trade study and inspect the report.
#eval tradeStudyWellFormed Architecture.Examples.Assurance.variantStudy
#eval analyzeTradeStudy Architecture.Examples.Assurance.variantStudy
```

For programmatic input, parse JSON with `parseArchitectureJson`, `parseTradeStudyJson`, `parsePolicyJson`, `parseBaselineJson`, or `parseRuntimeObservationsJson`. Each has a `...With` variant that takes an `allowUnknown : Bool` flag. Encode values with `encodeArchitecture`, `encodeTradeStudy`, `encodePolicyProfile`, and the report encoders. `sha256Hex` is available for hashing canonical JSON or baseline payloads.

The proof-carrying entry points are `checkArchitecture` and `checkTradeStudy`. They return wrappers whose validity fields record that the validation problem list is empty. Gate reports are produced by `gateReport` and `tradeStudyGateReport`. Reconciliation is handled by `runtimeIssuesFor` and `runtimeReconciliationReportWith`.

## How the modules fit together

```mermaid
flowchart TD
    K["Kernel/\nSyntax · Axioms · Witness\nConsistency · Independence"]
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

The `Kernel` folder holds the 47-field carrier (`Syntax.lean`), the ten `KernelAxiom` predicates (`Axioms.lean`), `baseArchitecture` (`Witness.lean`), and the metalogical proofs (`Consistency.lean`, `Independence.lean`).

The `Semantics` folder computes total, decidable checks for every domain, and `Specs` ties each executable function to an independent declarative `Prop` specification. `Codegen/Emit.lean` compiles gate-accepted architectures into K8s, SQL RBAC, TypeScript/Rust ports, OpenAPI 3.1 stubs, and fitness harnesses. `IO` handles strict unknown-key JSON parsing (`Json.lean`) and O(n) FIPS 180-4 SHA-256 (`Sha256.lean`).

## Documentation map

The docs are arranged as a short introduction to the model, a reference for using it, and four deep dives into the machinery.

[Kernel Axioms](docs/01-axioms.md) describes the carrier and the ten universal rules. [Consistency and Independence](docs/02-consistency-and-independence.md) explains what is proved about the axioms and why independence is narrower than it sounds. [Soundness and Limits](docs/03-soundness-and-limits.md) lists the proved guarantees and the outer boundary of the system.

[Evidence and Trade-offs](docs/04-evidence-and-tradeoffs.md) follows an assessment from its source and timestamps through goal status, diagnostics, dominance, and trade reports. [Coverage](docs/05-coverage.md) maps the model to architecture practice and shows what is intentionally left out. [JSON, CLI, and Policy](docs/06-json-cli-policy.md) covers the interchange format, commands, policies, waivers, baselines, and runtime reconciliation.

[API Reference](docs/07-api-reference.md) lists the main definitions and theorems by module. [Extending the Library](docs/08-extending.md) is a guide for adding a field, a check, a policy rule, a carrier relation, or a kernel axiom without breaking the proofs or the JSON contract.

The deep dives carry the details for the newer layers:

- [Mathematical Foundations](docs/09-mathematical-foundations.md) — how the `Architecture.Specs` layer works: declarative specifications, reflection theorems, bounded-search completeness, and the proof discipline behind the library.
- [Information Flow, Protocols, and Evolution](docs/10-information-flow-protocols-and-evolution.md) — transitive IFC with declassifiers, behavioral protocols and sync deadlock freedom, compositional refinement, and expand-contract migration safety.
- [Cryptography, Codegen, and Conformance](docs/11-cryptography-codegen-and-conformance.md) — pure Lean SHA-256 and HMAC-SHA256 attestation, the gate-enforced `emit` compiler, and code-to-architecture conformance.
- [Synthesizer and Architecture Walkthrough](docs/12-synthesizer-and-architecture-walkthrough.md) — the zero-dependency extractors and CEGIS synthesizer in `tools/`, and a full walkthrough from model to emitted, conformance-checked implementation.

Reading paths. If you are an engineer who wants to use the checker and trust its output, read `01`–`06`, then `11` and `12` for the codegen/attestation/extractor workflow, and keep `05` and `07` as reference. If you contribute formal methods, read `01`–`03` carefully, then `09`, then the layer chapters `10` and `11` next to their Lean modules, and use `08` as the contribution workflow.

## Verification and boundaries

The kernel is consistent and independent, and the executable kernel checker is reflected against `WellFormed`. Every domain predicate, validation and trade-study problem list, policy finding list, waiver matcher, reconciliation issue list, and gate acceptance flag has an independent specification and reflection theorem under `Architecture/Specs`. JSON parsing and CLI behavior remain boundary-level tests.

The checker reasons over the submitted finite model. It does not read source code or IaC (the external Python extractors produce model JSON that can be checked for conformance), authenticate telemetry, or prove that the model matches a deployed system. Evidence binding fields and gateway approvals are declared metadata. Under `--verified`, symmetric HMAC-SHA256 and SHA-256 envelope signatures are verified in pure Lean against declared attesters; asymmetric Ed25519/Sigstore verification still requires an external verifier. The full list of boundaries is in [Soundness and Limits](docs/03-soundness-and-limits.md).
