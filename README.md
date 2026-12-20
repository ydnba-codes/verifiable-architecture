<p align="center">
  <img src="assets/banner.png" alt="Verifiable Architecture" width="100%">
</p>

<h1 align="center">Verifiable Architecture</h1>

<p align="center">
  <strong>Turn software architecture into a finite model you can check, explain, and prove things about.</strong><br>
  A Lean 4 library, JSON/CLI checker, and agent skill for architecture rules, evidence, trade-offs, and policy gates.
</p>

<p align="center">
  <a href="LICENSE"><img alt="License: MITNC-1.0" src="https://img.shields.io/badge/License-MITNC--1.0-red.svg"></a>
  <img alt="Lean 4" src="https://img.shields.io/badge/Lean-4.37.1-0891b2">
  <img alt="Dependencies: none" src="https://img.shields.io/badge/dependencies-none-334155">
  <img alt="Version 1.0" src="https://img.shields.io/badge/version-1.0-059669">
</p>

---

## What is Verifiable Architecture?

**Verifiable Architecture** is a practical, machine-checked way to describe a software architecture and verify claims about it.

Instead of prose-only diagrams, you describe the architecture as a finite model: components and owners, interfaces and data stores, deployments, goals and evidence, decisions, modules, security zones, and trade options. The checker then answers precise questions:

- Is the description structurally complete and internally consistent?
- Is every owner, port, store, deployment placement, goal, and decision grounded?
- Is the recorded evidence fresh, version-matched, and tied to a declared source?
- Are goals aligned, violated, or still unverified?
- Which trade-offs are forced, which conflicts are critical, and which compromises are avoidable?
- Does the architecture pass a chosen policy profile (minimal, standard, or strict)?
- Does a runtime observation set drift from the declared model?

Because the checker is implemented and proved in Lean 4, the rules themselves are explicit and machine-checked: ten independent kernel axioms, proved consistency, proved independence, and reflected executable checks.

The formal library lives in **[`architecture-lean/`](architecture-lean/README.md)** — the model, proofs, JSON schemas, command-line checker, fixtures, and API documentation.

And **[`SKILL.md`](SKILL.md)** gives coding agents a ready-to-follow workflow for formalizing and verifying a real system with this repository.

<img src="assets/workflow.svg" alt="Workflow: model, validate, analyze, gate, report" width="100%">

---

## Get started in 2 minutes

### 1. Install Lean

Install [elan](https://github.com/leanprover/elan), the Lean toolchain manager:

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y
export PATH="$HOME/.elan/bin:$PATH"
```

### 2. Verify the repository

```bash
git clone <your-fork-or-this-repo> verifiable-architecture
cd verifiable-architecture/architecture-lean
lake build
./scripts/verify.sh
```

### 3. Check an architecture

```bash
# strict policy gate on the complete reference model
lake exe architecture-check validate-architecture examples/verified_architecture.json --strict

# a deliberately broken model (non-zero exit, JSON findings)
lake exe architecture-check validate-architecture examples/invalid_architecture.json

# a tiny model
lake exe architecture-check validate-architecture examples/minimal_architecture.json --minimal

# trade study with concrete architecture variants
lake exe architecture-check validate-trade examples/verified_trade_study.json --strict

# runtime drift against the model
lake exe architecture-check reconcile-architecture \
  examples/verified_architecture.json examples/runtime_observations.json
```

Or run the demo and Make targets:

```bash
lake exe architecture-demo
make verify      # inside architecture-lean/
```

---

## What you can verify

| Area | What the checker covers |
|---|---|
| **Kernel** | Unique IDs, component/goal/decision ownership, valid connectors and ports, data sovereignty, deployment grounding, goal-to-scenario-to-verification traceability, non-vacuous descriptions |
| **Evidence** | Assessment source/version/timestamp/expiry provenance, pass/fail/unknown verdicts, evidence conflicts, satisfied/violated/unverified goals |
| **Structure** | Module graph layer direction and cycles, port-contract compatibility, environments and failure domains, replica coverage, separation requirements |
| **Security** | Trust zones, component zones, data classifications, clearances, cross-zone gateway approval |
| **Quantitative** | Scenario thresholds over observed values and provenance-valid passing evidence |
| **Governance** | Owners as declared principals, decision records and links, waiver expiry, lifecycle retirement/deprecation, migration status |
| **Trade studies** | Forced trade-offs, critical conflicts, infeasible goals, Pareto dominance, avoidable compromise, option variants, weighted interval utility |
| **Runtime** | Component/unit placement drift, unknown runtime entities, artifact version mismatches, missing components |
| **Policy** | Configurable `minimal`, `standard`, and `strict` gates with explicit coverage and violation reports |

All checks operate on the submitted finite model. Evidence truth, model extraction from real systems, authenticated runtime telemetry, and deductive completeness are outside the guarantee — this is documented clearly in [Soundness and Limits](architecture-lean/docs/03-soundness-and-limits.md).

---

## CLI at a glance

```text
architecture-check validate-architecture FILE [--minimal|--standard|--strict|--profile NAME]
architecture-check validate-trade FILE [--minimal|--standard|--strict|--profile NAME]
architecture-check reconcile-architecture FILE OBSERVATIONS_FILE
```

- **Exit `0`** — accepted / clean.
- **Exit `1`** — rejected by validation, evidence, policy, or runtime drift; inspect the JSON report.
- **Exit `2`** — unreadable file, invalid JSON/schema-required field, or usage error.

Reports are deterministic JSON. Schemas and examples live in [`architecture-lean/schema/`](architecture-lean/schema/) and [`architecture-lean/examples/`](architecture-lean/examples/).

---

## How it works

1. **Describe** your system as an `Architecture` (JSON or Lean value): entities, relationships, evidence, goals, options, policy metadata.
2. **Validate** references, duplicates, provenance, and variants with `checkArchitecture` / `checkTradeStudy`.
3. **Analyze** diagnostics, goal alignment, conflicts, dominance, and weighted frontiers.
4. **Gate** with a policy profile; `gateReport` reports validation problems, diagnostics, invalid evidence, policy violations, and acceptance separately.
5. **Reconcile** supplied runtime observations against the model when you need drift detection.

The ten kernel axioms are independent and proved consistent in Lean. Additional layers are validated and policy-gated rather than folded into the kernel. See [Kernel Axioms](architecture-lean/docs/01-axioms.md) and [JSON, CLI, and Policy Profiles](architecture-lean/docs/06-json-cli-policy.md).

---

## Documentation

| Document | Contents |
|---|---|
| [Lean library README](architecture-lean/README.md) | Build, CLI, modules, Lean API quick start |
| [Kernel Axioms](architecture-lean/docs/01-axioms.md) | The finite carrier and the ten axioms |
| [Consistency and Independence](architecture-lean/docs/02-consistency-and-independence.md) | Witness models, proofs, what independence means |
| [Soundness and Limits](architecture-lean/docs/03-soundness-and-limits.md) | What is proved and what is deliberately outside scope |
| [Evidence and Trade-offs](architecture-lean/docs/04-evidence-and-tradeoffs.md) | Provenance, diagnostics, alignment, conflicts, dominance, weights |
| [Coverage](architecture-lean/docs/05-coverage.md) | How the model maps to architecture practice and school families |
| [JSON, CLI, and Policy Profiles](architecture-lean/docs/06-json-cli-policy.md) | Schemas, commands, defaults, profiles, exit codes |
| [API Reference](architecture-lean/docs/07-api-reference.md) | Modules, functions, types, and theorem names |
| [Extending the Library](architecture-lean/docs/08-extending.md) | How to add fields, checks, policies, or kernel axioms while preserving proofs and witness invariants |
| [Agent Skill](SKILL.md) | Step-by-step workflow for agents formalizing and verifying real systems |

---

## Repository layout

```text
.
├── README.md                     ← you are here
├── SKILL.md                      ← agent workflow for using this repo
├── LICENSE
├── CONTRIBUTING.md
├── assets/                       ← logo, banner, workflow diagram
└── architecture-lean/            ← Lean 4 library + JSON/CLI checker
    ├── Architecture/
    ├── CheckMain.lean            ← architecture-check CLI
    ├── Main.lean                 ← executable demo
    ├── docs/
    ├── examples/                 ← JSON fixtures
    ├── schema/                   ← JSON schemas
    └── scripts/                  ← verification and audit pipeline
```

---

## Development

```bash
cd architecture-lean
export PATH="$HOME/.elan/bin:$PATH"

lake build
lake exe architecture-demo
./scripts/verify.sh
```

`./scripts/verify.sh` checks:

- extension invariants (`scripts/check_extension.py`): kernel axiom/witness coverage, module reachability, schema field alignment, fixture coverage, and forbidden proof shortcuts;
- relative documentation links;
- `lake build` with a `declaration uses 'sorry'` warning gate;
- logical axiom dependencies of audited theorems;
- demo and CLI fixture behavior, including accepted/rejected models, malformed/read errors, schema-required-field rejection, and runtime reconciliation.

Contributions are welcome — see [CONTRIBUTING.md](CONTRIBUTING.md).

## License

MIT + No Claude License (MITNC-1.0). See [LICENSE](LICENSE).
