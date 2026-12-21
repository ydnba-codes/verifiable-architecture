# Verifiable Architecture: Lean Library

Lean 4 library, CLI, JSON schemas, and proofs for finite software architecture models.

For agent-driven use, install the [verifiable-architecture skill](../skills/verifiable-architecture/SKILL.md).

- Lean `v4.37.1`, no external dependencies, no Mathlib
- Ten kernel axioms with consistency and independence proofs
- `architecture-check` CLI and Lean API
- Closed JSON schemas and independent schema/CLI contract tests

## Build

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build architecture-check
lake exe architecture-demo
./scripts/verify.sh
```

The released binary requires no Lean install. See the root [README](../README.md) for downloads.

## CLI

```text
architecture-check validate-architecture FILE --as-of UNIX [options]
architecture-check validate-trade FILE --as-of UNIX [options]
architecture-check reconcile-architecture FILE OBSERVATIONS --as-of UNIX [options]
architecture-check show-policy [--minimal|--standard|--strict] [--output FILE]
architecture-check init [--output FILE]
architecture-check explain CODE
architecture-check --help | --version
```

`--as-of` is required for gate and reconcile commands. `FILE` can be `-` for stdin.

Options: `--minimal`, `--standard`, `--strict`, `--profile NAME`, `--policy FILE`, `--format json|pretty|sarif|junit`, `--output FILE`, `--baseline FILE`, `--write-baseline FILE`, `--max-observation-age SECONDS`, `--allow-unknown-fields`.

Exit codes: `0` accepted or clean, `1` rejected or drift, `2` usage, `3` I/O, `4` parse/decode. Errors are JSON on stderr. Reports include `schemaVersion`, `toolVersion`, input/model/policy SHA-256, profile, and `asOf`.

Examples:

```bash
lake exe architecture-check validate-architecture examples/verified_architecture.json --strict --as-of 100
lake exe architecture-check validate-trade examples/verified_trade_study.json --strict --as-of 100
lake exe architecture-check reconcile-architecture examples/verified_architecture.json examples/runtime_observations.json --strict --as-of 100
```

## What gets checked

| Area | Checks |
|---|---|
| Kernel | Unique IDs, ownership, port/connector direction, data sovereignty, deployment grounding, goal traceability, decision ownership, non-vacuity |
| Evidence | Source declaration, model version, freshness, expiry, verdict conflicts, binding metadata |
| Validation | Duplicate and dangling references, constraint codes, checked input wrappers |
| Modules and contracts | Layer direction, bounded cycle detection, port-contract compatibility |
| Deployment | Environments, failure domains, replica coverage, separation, production coverage |
| Security | Data classifications, clearances, trust zones, gateway approval metadata, trust downgrades |
| Quantitative | Threshold comparisons, observed values, observed units |
| Governance | Accepted decision records, links, waivers, lifecycle, migrations |
| Trade studies | Forced trade-offs, conflicts, dominance, weighted intervals, variant consistency |
| Runtime | Placement coverage, versions, digests, environment, duplicates, conflicts, provenance, freshness |
| JSON/CLI | Unknown-key rejection, closed schemas, report envelopes, baselines, SARIF/JUnit/pretty output |

The kernel and core gate/evidence/trade entry points have reflection or soundness theorems. Additional layers use decidable checks and tests. See [Soundness and Limits](docs/03-soundness-and-limits.md).

## Lean API

```lean
import Architecture

open Architecture

#eval kernelOk Architecture.Examples.verifiedArchitecture
#eval diagnosticIssues Architecture.Examples.verifiedArchitecture
#eval (gateReport PolicyProfile.strict
  Architecture.Examples.Assurance.verifiedArchitecture).accepted
#eval tradeStudyWellFormed Architecture.Examples.Assurance.variantStudy
#eval analyzeTradeStudy Architecture.Examples.Assurance.variantStudy
```

Entry points: `checkArchitecture`, `checkTradeStudy`, `gateReport`, `tradeStudyGateReport`, `policyViolations`, `rawPolicyViolations`, `waivedPolicyViolations`, `runtimeIssuesFor`, `runtimeReconciliationReportWith`, `parseArchitectureJsonWith`, `parsePolicyJsonWith`, `parseBaselineJsonWith`, `sha256Hex`.

## Modules

```text
Architecture/
├── Kernel/          Syntax, Axioms, Witness, Consistency, Independence
├── Semantics/       Evidence, Diagnostics, Tradeoffs, TradeReport, Validation,
│                    Modules, Contracts, Deployment, Security, Quantitative,
│                    Governance, Runtime, Weighted, Policy
├── IO/              Json, Sha256
└── Examples/        Valid, Issues, Tradeoffs, Validation, Assurance
```

## Docs

1. [Kernel Axioms](docs/01-axioms.md)
2. [Consistency and Independence](docs/02-consistency-and-independence.md)
3. [Soundness and Limits](docs/03-soundness-and-limits.md)
4. [Evidence and Trade-offs](docs/04-evidence-and-tradeoffs.md)
5. [Coverage](docs/05-coverage.md)
6. [JSON, CLI, and Policy](docs/06-json-cli-policy.md)
7. [API Reference](docs/07-api-reference.md)
8. [Extending the Library](docs/08-extending.md)
