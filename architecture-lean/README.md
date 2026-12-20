# Verifiable Architecture — Lean Library

<img src="../assets/logo.svg" width="88" align="right" alt="Verifiable Architecture logo">

A machine-checked Lean 4 library for modeling software architectures, validating their structure and evidence, analyzing trade-offs, and enforcing explicit policy gates.

- Lean `v4.37.1` (pinned in `lean-toolchain`)
- No external dependencies, no Mathlib, no project axioms, no `sorry`
- Executable JSON/CLI checker plus a Lean API
- Ten independent kernel axioms with proved consistency and independence


---

## Quick start

```bash
cd architecture-lean
export PATH="$HOME/.elan/bin:$PATH"

lake build
lake exe architecture-demo

lake exe architecture-check validate-architecture examples/verified_architecture.json --strict
lake exe architecture-check validate-trade examples/verified_trade_study.json --strict
lake exe architecture-check reconcile-architecture examples/verified_architecture.json examples/runtime_observations.json

python3 scripts/check_extension.py .
./scripts/verify.sh
```

`make` shortcuts: `make build`, `make demo`, `make cli`, `make audit`, `make extension-check`, `make verify`, `make clean`.

`./scripts/verify.sh` runs the forbidden-shortcut scanner (with self-test), documentation link check, `lake build` plus a sorry-warning gate, the axiom audit, the demo, and CLI fixture tests.

## What is checked

| Layer | Purpose |
|---|---|
| **Kernel** | Ten decidable axioms covering identifiers, ownership, interfaces, data sovereignty, deployment, goals, verification, decisions, and non-vacuity |
| **Evidence** | Provenance-valid assessments, three-valued goal status, conflicts, alignment |
| **Validation** | Structured reference/duplicate/constraint checks and checked input wrappers |
| **Analysis** | Diagnostics, forced trade-offs, critical conflicts, Pareto dominance, avoidable compromise, weighted interval utility |
| **Policy gates** | Configurable `minimal` / `standard` / `strict` profiles over validation, evidence, security, deployment, modules, contracts, governance, and coverage |
| **Reconciliation** | Compare supplied runtime observations against the declared model |

The kernel is a finite relational structure. Applications add modules, contracts, deployment domains, security classifications, governance records, thresholds, lifecycle data, and trade-study options through defaulted fields. All checks are finite and decidable.

## CLI

```text
architecture-check validate-architecture FILE [--minimal|--standard|--strict|--profile NAME]
architecture-check validate-trade FILE [--minimal|--standard|--strict|--profile NAME]
architecture-check reconcile-architecture FILE OBSERVATIONS_FILE
```

Exit codes: `0` accepted/clean, `1` rejected/drift, `2` read/decode/usage error. Output is deterministic JSON. The default profile is `standard`.

Schemas: [`schema/architecture.schema.json`](schema/architecture.schema.json), [`schema/trade-study.schema.json`](schema/trade-study.schema.json). Fixtures: [`examples/`](examples).

## Lean API

```lean
import Architecture

open Architecture

-- Kernel and evidence checks
#eval kernelOk Architecture.Examples.verifiedArchitecture
#eval diagnosticIssues Architecture.Examples.verifiedArchitecture
#eval (gateReport PolicyProfile.strict
  Architecture.Examples.Assurance.verifiedArchitecture).accepted

-- Validate inputs before trusting raw analyses
#eval architectureValid Architecture.Examples.Assurance.verifiedArchitecture
#eval tradeStudyWellFormed Architecture.Examples.Assurance.variantStudy

-- Trade-study analysis
#eval analyzeTradeStudy Architecture.Examples.Assurance.variantStudy
```

Key entry points:

- `checkArchitecture`, `CheckedArchitecture`, `architectureValidationProblems`
- `checkTradeStudy`, `CheckedTradeStudy`, `tradeStudyWellFormed`
- `gateReport`, `policyViolations`, `PolicyProfile`
- `diagnosticIssues`, `archOk`, `analyzeTradeStudy`
- `runtimeIssues`, `runtimeReconciliationReport`

## Modules

```text
Architecture/
├── Kernel/
│   ├── Syntax.lean          entity types and Architecture carrier
│   ├── Axioms.lean          ten axioms, Holds, WellFormed, reflection
│   ├── Witness.lean         reference model
│   ├── Consistency.lean     consistency proofs
│   └── Independence.lean    countermodels and independence proofs
├── Semantics/
│   ├── Evidence.lean        provenance, verdicts, goal status, alignment
│   ├── Diagnostics.lean     Issue, diagnosticIssues, archOk
│   ├── Tradeoffs.lean       options, alignment, conflicts, dominance, weights
│   ├── TradeReport.lean     TradeReport and membership theorems
│   ├── Validation.lean      validation problems, checked inputs, trade-study checks
│   ├── Modules.lean         layer direction and bounded cycle detection
│   ├── Contracts.lean       port-contract compatibility
│   ├── Deployment.lean      environments, failure domains, replicas, separation
│   ├── Security.lean        classifications, clearances, trust zones, gateways
│   ├── Quantitative.lean    thresholds and observed values
│   ├── Governance.lean      principals, decisions, waivers, lifecycle, migrations
│   ├── Runtime.lean         runtime observation reconciliation
│   ├── Weighted.lean        weighted/partial interval utility and robust dominance
│   └── Policy.lean          policy profiles, violations, gate reports
├── IO/Json.lean             JSON parsing, default merge, encoding
└── Examples/
    ├── Valid.lean           clean reference facts
    ├── Issues.lean          defect detection examples
    ├── Tradeoffs.lean       trade-study examples
    ├── Validation.lean      validation and provenance examples
    └── Assurance.lean       strict gate, variants, coverage, policy examples
```

## Verification and limits

The library proves consistency (`kernel_consistent`), independence (`kernel_independent`, `independent_substantive`), reflection for the kernel, diagnostics, and core trade predicates, and soundness/completeness entry points for validation and gates. Additional checks are decidable and covered by `decide` tests; not every check has a general `iff` theorem.

The library checks the submitted finite model. It does not prove runtime truth, evidence authenticity, extraction fidelity, or deductive completeness. See [Soundness and Limits](docs/03-soundness-and-limits.md).

## Documentation

1. [Kernel Axioms](docs/01-axioms.md)
2. [Consistency and Independence](docs/02-consistency-and-independence.md)
3. [Soundness and Limits](docs/03-soundness-and-limits.md)
4. [Evidence and Trade-offs](docs/04-evidence-and-tradeoffs.md)
5. [Coverage](docs/05-coverage.md)
6. [JSON, CLI, and Policy Profiles](docs/06-json-cli-policy.md)
7. [API Reference](docs/07-api-reference.md)
8. [Extending the Library](docs/08-extending.md)

## License

MIT + No Claude License (MITNC-1.0) — see [LICENSE](../LICENSE).
