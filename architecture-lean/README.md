# Verifiable Architecture: Lean Library

This folder contains the Lean 4 library, the command-line checker, the JSON schemas, and the tests. The root [README](../README.md) explains how to use the agent skill and the released binary. This page is for working with the library itself or embedding it in Lean.

## The idea in one page

A software architecture is hard to check with a compiler because it lives in diagrams, documents, and conventions. This library gives the description a precise shape. An `Architecture` is a record of finite lists: components and owners, ports and connectors, stores and access edges, deployment units and placements, goals and evidence, decisions, and optional metadata for modules, contracts, deployment domains, security, thresholds, governance, and trade studies.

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

The CLI has three operating commands: `validate-architecture`, `validate-trade`, and `reconcile-architecture`. Every one of them takes a trusted time with `--as-of`. The CLI replaces the model's `asOf` field with that value before checking evidence freshness.

```bash
lake exe architecture-check validate-architecture examples/verified_architecture.json --strict --as-of 100
lake exe architecture-check validate-trade examples/verified_trade_study.json --strict --as-of 100
lake exe architecture-check reconcile-architecture examples/verified_architecture.json examples/runtime_observations.json --strict --as-of 100
```

The helper command `init` writes a starter model. `show-policy` prints a resolved policy profile, and `explain CODE` prints a short remediation note for common violation codes. The full command reference, exit codes, JSON envelopes, and output formats are in [JSON, CLI, and Policy](docs/06-json-cli-policy.md).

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

The `Kernel` folder holds the types and the universal rules. `Syntax.lean` defines the carrier and its JSON codecs. `Axioms.lean` defines the ten `KernelAxiom` predicates, `Holds`, `WellFormed`, and the reflection lemmas. `Witness.lean` contains `baseArchitecture`, a small model used by the consistency proof. `Consistency.lean` and `Independence.lean` contain the metalogical results.

The `Semantics` folder builds on that kernel. `Evidence.lean` filters assessments by source, version, and freshness, then computes scenario and goal status. `Diagnostics.lean` collects kernel violations, evidence conflicts, goal problems, and cross-owner reads. `Validation.lean` adds duplicate, dangling-reference, and constraint checks across the extra layers. `Modules`, `Contracts`, `Deployment`, `Security`, `Quantitative`, and `Governance` each own one domain. `Runtime.lean` compares observations with the model. `Weighted.lean` and `TradeReport.lean` handle design comparisons. `Policy.lean` turns the configurable checks into violations, waivers, and gate reports.

The `IO` folder holds `Json.lean`, which handles strict unknown-key checks, default merging, parsers, and encoders, and `Sha256.lean`, a small pure Lean SHA-256 implementation used in report metadata. The `Examples` folder contains witnesses and `decide` tests that make the semantics concrete. You can read those tests as small worked examples of what each check accepts and rejects.

## Documentation map

The docs are arranged as a short introduction to the model and then a reference for using it.

[Kernel Axioms](docs/01-axioms.md) describes the carrier and the ten universal rules. [Consistency and Independence](docs/02-consistency-and-independence.md) explains what is proved about the axioms and why independence is narrower than it sounds. [Soundness and Limits](docs/03-soundness-and-limits.md) lists the proved guarantees and the outer boundary of the system.

[Evidence and Trade-offs](docs/04-evidence-and-tradeoffs.md) follows an assessment from its source and timestamps through goal status, diagnostics, dominance, and trade reports. [Coverage](docs/05-coverage.md) maps the model to architecture practice and shows what is intentionally left out. [JSON, CLI, and Policy](docs/06-json-cli-policy.md) covers the interchange format, commands, policies, waivers, baselines, and runtime reconciliation.

[API Reference](docs/07-api-reference.md) lists the main definitions and theorems by module. [Extending the Library](docs/08-extending.md) is a guide for adding a field, a check, a policy rule, or a kernel axiom without breaking the proofs or the JSON contract.

## Verification and boundaries

The kernel is consistent and independent, and the executable kernel checker is reflected against `WellFormed`. Every domain predicate, validation and trade-study problem list, policy finding list, waiver matcher, reconciliation issue list, and gate acceptance flag has an independent specification and reflection theorem under `Architecture/Specs`. JSON parsing and CLI behavior remain boundary-level tests.

The checker reasons over the submitted finite model. It does not read source code, verify signatures, authenticate telemetry, or prove that the model matches a deployed system. Evidence binding fields and gateway approvals are declared metadata. Strict policy checks that the fields are present and consistent, not that a cryptographic signature is valid. The full list of boundaries is in [Soundness and Limits](docs/03-soundness-and-limits.md).
