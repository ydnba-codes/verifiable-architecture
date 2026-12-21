# Verifiable Architecture — Lean Library

<img src="../assets/logo.svg" width="88" align="right" alt="Verifiable Architecture logo">

A machine-checked Lean 4 library for modeling software architectures, validating structure and evidence, analyzing trade-offs, enforcing explicit policy gates, and reconciling runtime observations.

- Lean `v4.37.1` (pinned in `lean-toolchain`)
- No external dependencies, no Mathlib, no project axioms, no `sorry`
- Standalone `architecture-check` CLI plus a Lean API
- Ten independent kernel axioms with proved consistency and independence
- Closed JSON Schemas, strict unknown-key rejection, versioned report contracts
- Trusted-time gates, custom policy files, real waivers, baselines, SARIF/JUnit output

---

## Quick start

### Released binary

```bash
curl -fsSL https://github.com/ydnba-codes/verifiable-architecture/releases/download/v1.0.0/architecture-check-linux-x86_64 -o architecture-check
chmod +x architecture-check
./architecture-check --version
./architecture-check init --output model.json
./architecture-check validate-architecture model.json --as-of 10 --format pretty
```

### From source

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build architecture-check
lake exe architecture-demo
./scripts/verify.sh
```

`./scripts/verify.sh` runs forbidden-shortcut scanning, extension invariants, documentation link checks, `lake build` with a `sorry`-warning gate, the axiom audit, the demo, the independent schema/CLI contract suite, and CLI smoke tests.

---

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

Options:

```text
--minimal | --standard | --strict   Policy preset (default: standard)
--profile NAME                     minimal | standard | strict
--policy FILE                      Custom policy JSON overlaid on standard
--as-of UNIX                       Required trusted verification time
--format json|pretty|sarif|junit   Output format (default: json)
--output FILE                      Write output to FILE
--baseline FILE                    Accept fingerprinted legacy findings
--write-baseline FILE              Write baseline for current findings
--max-observation-age SECONDS      Runtime freshness bound (default: 3600)
--allow-unknown-fields             Explicit opt-out from unknown-key rejection
```

`FILE` may be `-` to read from stdin. Flags are order-independent.

Exit codes: `0` accepted/clean, `1` rejected/drift, `2` usage, `3` I/O, `4` JSON parse/decode error. Successful reports go to stdout or `--output`; errors go to stderr as a schema-versioned JSON envelope.

Schemas: [`schema/`](schema/). Reports include `schemaVersion`, `toolVersion`, `inputSha256`, `modelSha256`, `policySha256`, `asOf`, `timeSource`, profile name, and existing gate fields. See [JSON, CLI, and Policy](docs/06-json-cli-policy.md).

---

## What is checked

| Layer | Purpose |
|---|---|
| **Kernel** | Ten decidable axioms: identifiers, ownership, interfaces, data sovereignty, deployment, goals, verification, decisions, non-vacuity |
| **Evidence** | Provenance-valid assessments, three-valued goal status, conflicts, alignment; strict expiry and binding metadata |
| **Validation** | Structured reference/duplicate/constraint checks and proof-carrying input wrappers |
| **Analysis** | Diagnostics, forced trade-offs, critical conflicts, Pareto dominance, avoidable compromise, weighted interval utility |
| **Policy gates** | Configurable profiles and custom JSON policy files over validation, evidence, security, deployment, modules, contracts, governance, and coverage |
| **Security** | Classifications, clearances, zones, trust-level downgrade checks, and gateway approvals with principal/expiry metadata |
| **Quantitative** | Thresholds with observed units, missing values, and unit mismatches |
| **Deployment** | Environments, production failure-domain coverage, replicas, separation requirements |
| **Governance** | Accepted decision records, links, waivers with rule/subject/expiry matching, lifecycle, migrations |
| **Runtime** | Placement coverage, per-component version/digest checks, environment matching, duplicate/conflict detection, provenance and freshness |
| **JSON/CLI** | Strict unknown-key validation, closed schemas, report/error schemas, deterministic compact JSON, SARIF/JUnit/pretty renderers, SHA-256 metadata |

All checks operate on the submitted finite model and caller-supplied observations. Evidence truth, source-code extraction, authenticated telemetry, and full reflection for additional layers remain outside the guarantee. See [Soundness and Limits](docs/03-soundness-and-limits.md).

---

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
- `gateReport`, `policyViolations`, `rawPolicyViolations`, `waivedPolicyViolations`, `PolicyProfile`
- `diagnosticIssues`, `archOk`, `analyzeTradeStudy`
- `runtimeIssuesFor`, `runtimeReconciliationReportWith`, `RuntimeIssue`, `RuntimeReconciliationReport`
- `parseArchitectureJsonWith`, `parseTradeStudyJsonWith`, `parsePolicyJsonWith`, `parseBaselineJsonWith`
- `sha256Hex`, `encodeArchitecture`, `encodePolicyProfile`

---

## Modules

```text
Architecture/
├── Kernel/
│   ├── Syntax.lean          entity types, Architecture carrier
│   ├── Axioms.lean          ten axioms, Holds, WellFormed, reflection
│   ├── Witness.lean         reference model
│   ├── Consistency.lean     consistency proofs
│   └── Independence.lean    countermodels and independence proofs
├── Semantics/
│   ├── Evidence.lean        provenance, freshness, verdicts, goal status
│   ├── Diagnostics.lean     Issue, diagnosticIssues, archOk
│   ├── Tradeoffs.lean       options, alignment, conflicts, dominance, weights
│   ├── TradeReport.lean     TradeReport and membership theorems
│   ├── Validation.lean      validation problems, checked inputs, trade checks
│   ├── Modules.lean         layer direction and bounded cycle detection
│   ├── Contracts.lean       port-contract compatibility
│   ├── Deployment.lean      environments, failure domains, replicas, separation
│   ├── Security.lean        classifications, clearances, zones, gateways, trust levels
│   ├── Quantitative.lean    thresholds, observed units, and measurements
│   ├── Governance.lean      principals, decisions, waivers, lifecycle, migrations
│   ├── Runtime.lean         policy-aware reconciliation and observation coverage
│   ├── Weighted.lean        weighted/partial interval utility and robust dominance
│   └── Policy.lean          profiles, raw/waived violations, gate reports
├── IO/
│   ├── Json.lean            strict key validation, defaults, parsers, encoders
│   └── Sha256.lean          pure Lean SHA-256 for report integrity metadata
└── Examples/
    ├── Valid.lean           clean reference facts
    ├── Issues.lean          defect detection examples
    ├── Tradeoffs.lean       trade-study examples
    ├── Validation.lean      validation and provenance examples
    └── Assurance.lean       gate, variants, coverage, policy examples
```

---

## Verification and limits

The library proves kernel consistency and independence, kernel reflection, diagnostic soundness/completeness, trade-study alignment/dominance membership, validation entry points, and gate acceptance characterizations. Additional layers remain decidable checks covered by `decide` examples and CLI/schema tests; they do not each have a general declarative-spec reflection theorem.

The gate checks the submitted finite model and declared metadata. It does not prove source-code extraction fidelity, evidence authenticity, runtime telemetry authenticity, or that an unmodeled concern is satisfied. Evidence binding fields and gateway approvers are required by strict policy but are **not** cryptographically verified by the CLI.

---

## Documentation

1. [Kernel Axioms](docs/01-axioms.md)
2. [Consistency and Independence](docs/02-consistency-and-independence.md)
3. [Soundness and Limits](docs/03-soundness-and-limits.md)
4. [Evidence and Trade-offs](docs/04-evidence-and-tradeoffs.md)
5. [Coverage](docs/05-coverage.md)
6. [JSON, CLI, and Policy](docs/06-json-cli-policy.md)
7. [API Reference](docs/07-api-reference.md)
8. [Extending the Library](docs/08-extending.md)

## License

MIT + No Claude License (MITNC-1.0) — see [LICENSE](../LICENSE). Custom source-available terms; not OSI-approved.
