# Extending the Library

This guide explains how to add new architecture concepts, checks, policies, or kernel rules while preserving the library's proofs, witnesses, and tooling contracts.

The central rule: **an addition is complete only when its model fields, checks, proofs or tests, JSON surface, and documentation are all updated together.**

## 1. Choose the right layer

| You are adding | Where it belongs | Why |
|---|---|---|
| A new structural property that must hold for every architecture | Kernel axiom in `Architecture/Kernel/Axioms.lean` | Every accepted architecture must satisfy it; requires consistency and independence proofs |
| A new entity, relation, or metadata field | `Architecture/Kernel/Syntax.lean` with a default | Existing witnesses and records remain valid values; validation/policy can opt in |
| A finite check, analysis, report field, or classification | A module under `Architecture/Semantics/` | Decidable computation over submitted values; keep the kernel small |
| An opt-in requirement or threshold | `Architecture/Semantics/Policy.lean` | Configurable policy is separate from kernel axioms and checked through `gateReport` |
| A new JSON/CLI behavior | `Architecture/IO/Json.lean`, `CheckMain.lean`, `schema/`, `examples/` | Interchange and command-line contracts |

Prefer adding validation, analysis, or policy before adding a kernel axiom. A kernel axiom is a universal commitment that requires new witnesses and proofs.

## 2. Invariants every addition must preserve

The extension checker enforces the mechanical invariants automatically:

```bash
cd architecture-lean
export PATH="$HOME/.elan/bin:$PATH"
python3 scripts/check_extension.py .
```

It checks:

1. No forbidden proof shortcuts: no Lean `axiom`, `sorry`, `sorryAx`, `admit`, `native_decide`, or `ofReduceBool`.
2. Every `Architecture` field has a default, so existing witnesses and JSON records remain valid.
3. `KernelAxiom` constructors, `kernelAxioms`, `checkAxiom`, and `KernelAxiom.label` agree exactly.
4. `kernel_consistent` and `kernel_consistent_no_violations` exist; `kernel_independent`, `removing_any_axiom_enlarges_models`, and one `independent_<axiom>` theorem per axiom exist.
5. Every Lean module under `Architecture/` is imported transitively from `Architecture.lean`.
6. JSON schemas cover exactly the `Architecture` and `TradeStudy` fields, and `required` matches fields without defaults.
7. Every `examples/*.json` fixture is exercised by `scripts/verify.sh`.
8. `scripts/AxiomAudit.lean` audits the core consistency and independence theorems.

`./scripts/verify.sh` then checks the build, sorry warnings, documentation links, logical axiom dependencies, demo, and CLI fixtures.

## 3. Adding model fields

1. Add the new type(s) in `Architecture/Kernel/Syntax.lean` with `deriving DecidableEq, Repr, Inhabited, ToJson, FromJson`.
2. Append the field to `Architecture` with a default (`:= []`, `:= 0`, `:= false`, `:= none`, etc.). Never add a required `Architecture` field: existing witnesses, `baseArchitecture`, `emptyArchitecture`, and `broken*` must remain valid without edits.
3. Add reference checks to `architectureValidationProblems` in `Architecture/Semantics/Validation.lean`:
   - duplicate assignments (`duplicateProblems`),
   - dangling references (`danglingProblems`),
   - invalid local constraints (`invalidConstraint`).
4. If the field is optional metadata, expose checks in a domain module and add a `PolicyProfile` flag in `Policy.lean`. Default the flag to `false` unless it belongs in an explicit preset.
5. Update `Architecture/IO/Json.lean`:
   - add the field to the relevant strict key validator when it creates a new object shape;
   - add a JSON template to `normalizeArchitectureFields` / default merging if the field is optional;
   - update parse/encode functions if the root shape changes.
6. Update the closed schemas under `schema/` (including report schemas if a report field changes) and `schema/README.md`. Required fields must match fields without defaults.
7. Add a fixture under `examples/` and exercise it in `scripts/verify.sh` or `scripts/check_schemas.py`.
8. Add `decide`-tested examples (accept and reject cases) in `Architecture/Examples/` or the owning module.
9. Update `docs/` (`01-axioms.md` if the carrier changes, `05-coverage.md` if coverage changes, `06-json-cli-policy.md` for CLI/JSON/policy changes, `07-api-reference.md` for new symbols).

## 4. Adding a decidable check or analysis

Use this shape for a new finite check:

```lean
-- 1. Executable predicate
def fooOk (A : Architecture) : Bool := ...

-- 2. Declarative specification
def FooOk (A : Architecture) : Prop := ...

-- 3. Reflection theorem (preferred where feasible)
theorem fooOk_eq_true_iff (A : Architecture) :
    fooOk A = true ↔ FooOk A := by
  ...

-- 4. Concrete positive/negative tests
theorem foo_accepts_example : fooOk exampleOk = true := by decide
theorem foo_rejects_example : fooOk exampleBad = false := by decide
```

Requirements:

- Prefer a total, structurally recursive or list-based decidable function; no `partial` checks in proofs.
- Prove a `Bool = true ↔ Prop` theorem when feasible. If a full specification is not practical, prove soundness/completeness for the intended direction and document the gap.
- Add negative tests, not only happy-path examples.
- Wire the result into `Issue`, validation, policy, or `TradeReport` only when it has a clear consumer; otherwise keep it in its module.
- Do not call the check "verified" unless the theorem and its assumptions are stated.

To add a result to policy:

1. Add a `PolicyViolation` constructor in `Policy.lean`.
2. Add a `PolicyProfile` flag (default `false`) and include it in `policyViolations` when enabled.
3. Decide whether `PolicyProfile.strict` should enable it and whether missing metadata requires a `coverageCheck`.
4. Add tests showing reject when enabled, ignore when disabled, and `gateReport P A |>.accepted` behavior.
5. Update `docs/06-json-cli-policy.md` and `docs/07-api-reference.md`.

If the result appears in JSON:

- add a `ToJson`/`FromJson` deriving clause on new structures,
- update the relevant schema,
- update or add a fixture and `scripts/verify.sh` assertion,
- update `Architecture/IO/Json.lean` only if parsing/defaulting changes.

## 5. Adding a kernel axiom

A kernel axiom changes the universal contract. Complete all steps:

1. **Carrier and check**
   - Add a `KernelAxiom` constructor in `Architecture/Kernel/Axioms.lean`.
   - Add a decidable predicate `myAxiom (A : Architecture) : Bool`.
   - Add the constructor to `kernelAxioms` (no duplicates).
   - Add its case to `checkAxiom` and a non-empty label to `KernelAxiom.label`.
   - Ensure `Holds .myAxiom A` is definitionally `checkAxiom .myAxiom A = true`.

2. **Consistency**
   - Make `baseArchitecture` in `Architecture/Kernel/Witness.lean` satisfy the new axiom (or provide a different witness and update `Consistency.lean`).
   - Keep/prove `baseArchitecture_wellFormed` and `kernel_consistent`.
   - Keep `kernel_consistent_no_violations` passing.

3. **Independence**
   - Build a finite witness model that satisfies every other axiom and fails only the new one. Use an existing `broken*` model or `emptyArchitecture` pattern.
   - Prove `Independent .myAxiom`, normally:
     ```lean
     theorem independent_myAxiom : Independent .myAxiom :=
       independent_of_witness (ax := .myAxiom) (A := brokenMyAxiom) (by decide)
     ```
   - Add the new branch to the case split in `kernel_independent` in `Architecture/Kernel/Independence.lean`.
   - Keep `removing_any_axiom_enlarges_models` derived from `kernel_independent`.

4. **Witness impact**
   - Re-check all existing independence witnesses: adding an axiom may cause an old witness to fail the new axiom. Update the witness models or proofs until every `independent_<old>` still checks.
   - Verify the empty architecture still fails only `substantive` (or document the intended change).

5. **Documentation and audit**
   - Add the axiom row to `docs/01-axioms.md` (formulation, rationale, not claimed).
   - Add the witness row and diagonal reason to `docs/02-consistency-and-independence.md`.
   - Update `docs/07-api-reference.md`.
   - Add the new `independent_myAxiom` and any new witness facts to `scripts/AxiomAudit.lean` as appropriate.
   - Run `python3 scripts/check_extension.py .` and `./scripts/verify.sh`.

6. **Evaluate the cost**
   - If the rule is a product or domain policy rather than a universal foundation rule, do not add a kernel axiom. Add a validation or policy check instead.
   - Independence proves non-derivability relative to the current signature and axiom list; adding a constructor changes that axiom set, so the proof and docs must be regenerated, not assumed.

## 6. Worked skeleton: a new module

```lean
import Std
import Lean.Data.Json
import Architecture.Kernel.Syntax

namespace Architecture

open Lean

structure Budget where
  scenario : Id
  maxMs : Nat
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

def budgetMet (b : Budget) (observedMs : Nat) : Bool :=
  observedMs <= b.maxMs

/-- Declarative form; contexts that only need the inequality stay readable. -/
def BudgetMet (b : Budget) (observedMs : Nat) : Prop :=
  observedMs ≤ b.maxMs

theorem budgetMet_eq_true_iff (b : Budget) (observedMs : Nat) :
    budgetMet b observedMs = true ↔ BudgetMet b observedMs := by
  simp [budgetMet, BudgetMet]

end Architecture
```

Then, depending on purpose:

- put `budgets : List Budget := []` in `Architecture`,
- validate that each `budget.scenario` is declared and assigned once,
- add a `requireBudgets` policy flag if opt-in,
- add the field to the strict key validator and closed schema if JSON-visible,
- add a fixture and a `scripts/check_schemas.py` assertion if CLI-visible,
- add positive/negative example theorems,
- run the extension checker, schema checker, and full verification.

Do not add an unchecked Lean `axiom` to assert a budget fact. Keep measured inputs as data (`Assessment.observed`, thresholds, observations) and keep the checker decidable.

## 7. Verification workflow

Run these after every extension:

```bash
cd architecture-lean
export PATH="$HOME/.elan/bin:$PATH"

python3 scripts/check_extension.py .
python3 scripts/check_schemas.py
lake build architecture-check
./scripts/verify.sh
```

Or use Make:

```bash
make extension-check
make verify
```

Expected result: extension invariants pass, no forbidden shortcuts, build succeeds without sorry warnings, documentation links resolve, the axiom audit guard confirms every audited declaration uses only `[propext, Classical.choice, Quot.sound]`, independent schema/CLI contract tests pass, and CLI smoke tests pass.

## 8. Definition of done

- [ ] New model fields are defaulted or not part of `Architecture`; existing witnesses still typecheck.
- [ ] Kernel axiom additions have a consistency witness, a diagonal independence witness, `independent_<name>`, updated `kernel_independent`, updated `AxiomAudit`, and updated axiom/witness docs.
- [ ] New checks are decidable, tested with accept and reject examples, and have a reflection theorem or an explicit soundness/completeness note.
- [ ] New policy checks have a default-off flag, a `PolicyViolation`, preset decision, and gate tests.
- [ ] JSON-visible changes update strict validators, default templates, closed schemas, report schemas if needed, fixtures, `check_schemas.py`/`verify.sh`, and docs.
- [ ] New optional Assessment/Waiver/ZoneGateway/RuntimeObservation fields are added to the corresponding JSON default templates; CLI/report changes update `architecture-report`/`trade-report`/`reconcile-report`/`error` schemas.
- [ ] Every new module is imported from `Architecture.lean`.
- [ ] `python3 scripts/check_extension.py .` and `./scripts/verify.sh` pass.
- [ ] Documentation states both what is checked and what remains external or unproved.
