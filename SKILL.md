---
name: verifiable-architecture
description: Formalize a software architecture into the Verifiable Architecture model, validate it, analyze evidence and trade-offs, apply policy gates, and/or use or extend the Lean 4 library. Use when asked to model or verify an architecture, audit architecture evidence, check deployment/security/governance rules, compare design options, reconcile runtime observations, or work on this repository.
---

# Verifiable Architecture Skill

Use this skill to turn a software system's architecture into a finite, checkable model and verify it with the Lean 4 checker in `architecture-lean/`.

## What this repository gives you

- **Finite model**: `Architecture` describes components, owners, ports/connectors, stores/data access, deployment units/placements, goals, scenarios, fitness functions, assessments, decisions, modules/layers, contracts, environments/failure domains, security zones/classifications, thresholds, lifecycle/waivers, and principals.
- **Kernel**: ten decidable axioms in `Architecture/Kernel/Axioms.lean`, with proved consistency and independence.
- **Validation**: `architectureValidationProblems` / `checkArchitecture` and `tradeStudyProblems` / `checkTradeStudy`.
- **Analyses**: evidence status, diagnostics, forced trade-offs, critical conflicts, Pareto dominance, avoidable compromise, weighted interval utility, variant consistency.
- **Policy profiles**: `minimal`, `standard`, `strict` with explicit `gateReport` acceptance.
- **JSON/CLI**: `architecture-check` plus schemas in `architecture-lean/schema/`.

## Core workflow

1. **Inventory the real system from evidence.**
   - Read the repository, manifests, IaC, API specs, tests, dashboards, ADRs, service catalog, and deployment config.
   - Record facts; do not invent owners, evidence, or assessments.
   - State assumptions and unverified items explicitly.

2. **Build the JSON model** (schema: `architecture-lean/schema/architecture.schema.json`).
   - Start from `architecture-lean/examples/minimal_architecture.json`, `verified_architecture.json`, or generate from the system inventory.
   - Required structural pieces for a kernel-valid architecture:
     - `components`, `componentOwners`, `ports`, `connectors` (if any)
     - `stores`, `storeOwners`, `writes`, `reads`
     - `deploymentUnits`, `placements`
     - `goals`, `goalOwners`, `scenarios`, `fitnessFunctions`, `assessments`
     - `decisions`, `decisionOwners`
     - `evidenceSources`, `modelVersion`, `asOf`
   - Add only the optional layers needed for the question:
     - `principals`, `decisionRecords`, `decisionLinks`
     - `modules`, `moduleDependencies`, `layers`, `moduleLayers`, `portContracts`
     - `environments`, `environmentUnits`, `failureDomains`, `unitDomains`, `replicaPolicies`, `separationRequirements`
     - `trustZones`, `componentZones`, `dataClassifications`, `componentClearances`, `zoneGateways`
     - `scenarioThresholds`
     - `lifecycle`, `migrations`, `waivers`
   - `Assessment` fields: required `scenario`, `verdict` (`pass`/`fail`/`unknown`), `source`, `artifactVersion`, `recordedAt`; optional `expiresAt`, `observed`.
   - Evidence is valid only when source is declared in `evidenceSources`, `artifactVersion == modelVersion`, `recordedAt <= asOf`, and it is not expired at `asOf`. Invalid evidence is ignored for goal status and reported by validation.
   - Fields with defaults can be omitted at the architecture object level. Do not omit required array-element fields.

3. **Validate structure and references.**
   ```bash
   cd architecture-lean
   export PATH="$HOME/.elan/bin:$PATH"
   lake exe architecture-check validate-architecture ../path/to/architecture.json --minimal
   ```
   - Exit `0`: accepted. Exit `1`: rejected (read JSON report). Exit `2`: read/JSON/usage error.
   - Fix `validationProblems` before adding policy expectations.

4. **Run the gate with the right policy profile.**
   ```bash
   lake exe architecture-check validate-architecture ../path/to/architecture.json --standard
   lake exe architecture-check validate-architecture ../path/to/architecture.json --strict
   ```
   - `minimal`: kernel + validation + `archOk`, without owner-principal/waiver/retirement policy.
   - `standard`: adds owner principals, decision records/links, module policy, expiry/retirement hygiene, and minimum component/goal/scenario counts.
   - `strict`: enables all policy checks and metadata coverage: security assignments, scenario thresholds, module presence, lifecycle records, replica policies, min decisions/trade options, no cross-owner reads, no self-connectors, contracts, deployment domains.
   - Checks tied to absent optional elements remain conditional. Missing metadata required by `strict` is reported as `coverageShortfall`.

5. **Analyze evidence and trade-offs.**
   - Architecture reports include `diagnosticIssues`, `invalidAssessments`, `policyViolations`, `archOk`, and `accepted`.
   - Trade study JSON shape: `architecture-lean/schema/trade-study.schema.json`.
     - `architecture` is required.
     - `options`: `[{ "id": "...", "satisfies": ["goal-id", ...] }]`; IDs must be unique and satisfied IDs must be declared goals.
     - `chosen`: option ID or `null`.
     - Optional `goalWeights`, `weightedOptions` (`scores`: `{goal, low, high}`), `variants` (`{optionId, architecture}`).
     - When variants are supplied, each variant architecture must validate and `satisfies` must equal the goals satisfied by that variant's provenance-valid evidence.
   ```bash
   lake exe architecture-check validate-trade ../path/to/trade-study.json --strict
   ```
   - Read `problems`, `report` (`forcedTradeoffs`, `criticalConflicts`, `chosenDominatedBy`, `sacrificedGoals`, `infeasibleGoals`, alignment flags), `weightedFrontier`, and `weightedChosenDominatedBy`.
   - Trade conclusions are relative to the explored options only.

6. **Reconcile runtime observations.**
   - Observations JSON: `[{"component":"...", "unit":"...", "artifactVersion":1}]`.
   - Run:
     ```bash
     lake exe architecture-check reconcile-architecture architecture.json observations.json
     ```
   - Exit `0` clean, `1` drift/issues/invalid architecture, `2` read/parse error.
   - Observations are trusted input; the runtime report is not part of `PolicyProfile`.

7. **Report findings faithfully.**
   - Separate: model defect, missing/invalid evidence, policy violation, design trade-off, runtime drift, and external/runtime unknown.
   - Never say an architecture is "verified" without naming the predicate and profile. Good wording: "passes strict policy gate on the submitted model at `asOf`", "aligned under provenance-valid recorded evidence", "no forced trade-off in the explored option set".
   - State that evidence truth, extraction fidelity, authenticated runtime telemetry, and unmodeled semantics are outside the Lean guarantee.

## Policy profile quick reference

| Setting | minimal | standard | strict |
|---|---:|---:|---:|
| owner principals | false | true | true |
| decision records/links | false | true | true |
| module policy | false | true | true |
| reject expired waivers | false | true | true |
| retired components in use | false | true | true |
| no cross-owner reads | false | false | true |
| forbid self-connectors | false | false | true |
| connector contracts | false | false | true |
| deployment domains / replica coverage | false | false | true |
| security policy + coverage | false | false | true |
| quantitative thresholds + coverage | false | false | true |
| deprecated/migrations policy | false | false | true |
| module/lifecycle coverage | false | false | true |
| option variants | false | false | true |
| min components/goals/scenarios | 0 | 1 | 1 |
| min decisions | 0 | 0 | 1 |
| min trade options | 0 | 0 | 2 |

## Using the Lean library directly

```lean
import Architecture
open Architecture

-- Validate before relying on raw analysis
#check checkArchitecture
#check checkTradeStudy
#check gateReport
#check diagnosticIssues
#check analyzeTradeStudy

-- Examples
#eval architectureValid Architecture.Examples.Assurance.verifiedArchitecture
#eval (gateReport PolicyProfile.strict
  Architecture.Examples.Assurance.verifiedArchitecture).accepted
#eval tradeStudyWellFormed Architecture.Examples.Assurance.variantStudy
```

For programmatic use, parse with `parseArchitectureJson` / `parseTradeStudyJson` / `parseRuntimeObservationsJson`, inspect gate reports (`gateReport`, `tradeStudyGateReport`), and print with `encodeArchitectureReport` / `encodeTradeStudyReport` / `encodeJson`.

Key theorem contracts:
- `checkArchitecture_ok_iff`, `checkArchitecture_ok_sound`, `checkedArchitecture_kernelOk`
- `checkTradeStudy_ok_iff`, `checkTradeStudy_ok_sound`
- `gateReport_accepted_iff`, `tradeStudyGateReport_accepted_iff`
- `mem_invalidAssessments_iff`
- Kernel: `kernel_consistent`, `kernel_independent`, `removing_any_axiom_enlarges_models`

## Extending the library

Read `architecture-lean/docs/08-extending.md` before changing the library. It gives the full guide; these are the operating rules.

### Choose the layer first

- **New entity/field/metadata** → add a defaulted field to `Architecture` in `Kernel/Syntax.lean`; add duplicate/dangling checks in `Semantics/Validation.lean`; add a `PolicyProfile` flag if opt-in; update JSON schema/fixtures and docs.
- **New finite check or analysis** → add a decidable function in `Architecture/Semantics/`, define its declarative `Prop` when feasible, prove `check = true ↔ Spec`, and add accept/reject `decide` tests.
- **New policy rule** → add a `PolicyViolation`, a default-off `PolicyProfile` flag, wire it into `policyViolations` (and `strict` if appropriate), add coverage checks if metadata is required, and test gate acceptance/rejection.
- **New kernel axiom** → only for a universal architecture contract. Update `KernelAxiom`, `kernelAxioms`, `checkAxiom`, `KernelAxiom.label`, the consistency witness, an independence witness + `independent_<name>`, `kernel_independent`, `removing_any_axiom_enlarges_models`, `scripts/AxiomAudit.lean`, and docs `01`/`02`/`07`.
- **JSON/CLI changes** → update `Architecture/IO/Json.lean` if parsing changes, `schema/*.json`, `examples/*.json`, `scripts/verify.sh` fixtures, and `CheckMain.lean` if commands change.

### Non-negotiables

- No Lean `axiom`, `sorry`, `admit`, or `native_decide`; use `decide` for closed finite checks and real proofs for general claims.
- Every `Architecture` field must have a default so existing witnesses and records remain valid values.
- Every Lean module under `Architecture/` must be reachable from `Architecture.lean`.
- JSON schemas must match the struct fields and required fields exactly; required fields are never synthesized by parsing.
- New kernel axioms require fresh consistency and independence witnesses; old witnesses must still satisfy the enlarged axiom set.
- Do not call a check "verified" unless the theorem and its assumptions are stated; extension predicates without reflection theorems should be documented as decidable checks with tests.

### Extension verification workflow

```bash
cd architecture-lean
export PATH="$HOME/.elan/bin:$PATH"

# Static extension invariants: forbidden tokens, kernel coverage, witness theorems,
# module reachability, schema alignment, fixtures, audit coverage
python3 scripts/check_extension.py .

# Optional targeted checks while developing
lake build
lake env lean scripts/AxiomAudit.lean

# Full gate: invariants, links, fresh build + sorry-warning check, axiom audit, demo, CLI
./scripts/verify.sh
```

Make shortcuts: `make extension-check`, `make verify`, `make build`.

### Definition of done

- [ ] New fields defaulted; validation/policy checks wired; tests cover accept and reject cases.
- [ ] Reflection or soundness/completeness theorem added where claimed; documented limits remain honest.
- [ ] Kernel changes have consistency and diagonal independence witnesses and updated docs/audit.
- [ ] Schemas/fixtures/CLI checks updated for any JSON-visible change.
- [ ] `python3 scripts/check_extension.py .` and `./scripts/verify.sh` pass.
- [ ] Docs updated: `01-axioms.md`, `05-coverage.md` if coverage changes, `06-json-cli-policy.md` if policy/CLI changes, `07-api-reference.md` for symbols, and `08-extending.md` if the extension workflow itself changes.

## Files to read

- `architecture-lean/README.md`
- `architecture-lean/docs/01-axioms.md` through `docs/08-extending.md`
- `architecture-lean/schema/architecture.schema.json`
- `architecture-lean/schema/trade-study.schema.json`
- `architecture-lean/examples/`
