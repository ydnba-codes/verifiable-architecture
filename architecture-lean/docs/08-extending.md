# Extending the Library

An addition is complete when its model fields, checks or proofs, JSON surface, fixtures, and docs are updated together.

## Choose the layer

| Change | Location |
|---|---|
| Universal structural rule | `Architecture/Kernel/Axioms.lean`, plus consistency and independence proofs |
| New entity, relation, or metadata | `Architecture/Kernel/Syntax.lean` with a default |
| Finite check or analysis | `Architecture/Semantics/` |
| Opt-in requirement or threshold | `Architecture/Semantics/Policy.lean` |
| JSON or CLI behavior | `Architecture/IO/Json.lean`, `CheckMain.lean`, `schema/`, `examples/` |

Prefer validation, analysis, or policy before adding a kernel axiom. A kernel axiom needs new witnesses and proofs.

## Invariants to preserve

Run `python3 scripts/check_extension.py .` from `architecture-lean/`. It checks:

1. No Lean `axiom`, `sorry`, `sorryAx`, `admit`, `native_decide`, or `ofReduceBool` in the library.
2. Every `Architecture` field has a default.
3. `KernelAxiom`, `kernelAxioms`, `checkAxiom`, and `KernelAxiom.label` agree.
4. Consistency and independence theorems exist, including one `independent_<axiom>` per axiom.
5. Every module under `Architecture/` is imported from `Architecture.lean`.
6. Top-level schema properties match `Architecture` and `TradeStudy` fields and required keys match fields without defaults.
7. Every `examples/*.json` fixture is referenced by the verification scripts.
8. `scripts/AxiomAudit.lean` names the core consistency and independence theorems.

`scripts/verify.sh` then runs the forbidden-shortcut check, extension check, doc links, build, `sorry`-warning gate, axiom audit, demo, `scripts/check_schemas.py`, and CLI smoke tests.

## Add model fields

1. Add the type in `Architecture/Kernel/Syntax.lean` with `deriving DecidableEq, Repr, Inhabited, ToJson, FromJson`.
2. Append the field to `Architecture` with a default. Do not add a required top-level field; existing witnesses must remain valid.
3. Add reference checks to `architectureValidationProblems` in `Validation.lean`: duplicates, dangling references, and local constraints.
4. Add domain checks in the owning module. Add a `PolicyProfile` flag in `Policy.lean` if the rule is optional, and add a `PolicyViolation` constructor and waiver rule/subjects.
5. Update `Architecture/IO/Json.lean`:
   - add object shapes to the strict key validators;
   - add a template to `normalizeArchitectureFields` or the parser if the field is optional;
   - update the relevant default merging.
6. Update closed schemas under `schema/`, including report schemas when report fields change. Add properties for new object types and update `schema/README.md`.
7. Add a fixture under `examples/` and exercise it in `scripts/check_schemas.py` or `scripts/verify.sh`.
8. Add `decide` tests for accept and reject cases.
9. Update `docs/03-soundness-and-limits.md`, `docs/04-evidence-and-tradeoffs.md`, `docs/06-json-cli-policy.md`, and `docs/07-api-reference.md` where behavior or symbols change.

## Add a check or analysis

```lean
def fooOk (A : Architecture) : Bool := ...

def FooOk (A : Architecture) : Prop := ...

theorem fooOk_eq_true_iff (A : Architecture) :
    fooOk A = true ↔ FooOk A := by
  ...

theorem foo_accepts_example : fooOk exampleOk = true := by decide
theorem foo_rejects_example : fooOk exampleBad = false := by decide
```

Requirements:

- Use a total, structurally recursive or list-based function. Do not use `partial` in proofs.
- Prove `Bool = true ↔ Prop` when practical. Otherwise prove soundness or completeness for the intended direction and state the gap.
- Add both accept and reject tests.
- Wire the result into `Issue`, validation, policy, or `TradeReport` when it has a consumer. Otherwise keep it in its module.
- Do not call a check verified unless the theorem and assumptions are stated.

To make a result a policy violation:

1. Add a `PolicyViolation` constructor, rule string, and subject list in `Policy.lean`.
2. Add a `PolicyProfile` flag with default `false` and include it in `rawPolicyViolations` when enabled.
3. Decide whether `PolicyProfile.strict` enables it and whether missing metadata needs a `coverageCheck`.
4. Test reject, disabled, and accepted cases, including waiver matching.

## Add a kernel axiom

1. Add a constructor to `KernelAxiom`, a decidable predicate, an entry in `kernelAxioms`, a `checkAxiom` case, and a non-empty label.
2. Update `baseArchitecture` or provide another model satisfying `WellFormed`; keep `kernel_consistent` and `kernel_consistent_no_violations`.
3. Add an independence witness for the new axiom and update `kernel_independent`, `removing_any_axiom_enlarges_models`, and all existing independence witnesses if needed.
4. Update `scripts/AxiomAudit.lean`.
5. Update `docs/01-axioms.md`, `docs/02-consistency-and-independence.md`, and `docs/07-api-reference.md`.
6. Run `python3 scripts/check_extension.py .`, `python3 scripts/check_schemas.py`, and `./scripts/verify.sh`.

If the rule is domain policy rather than a universal contract, add validation or policy instead. Independence is relative to the current axiom set; adding a constructor changes that set.

## Worked module skeleton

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

def BudgetMet (b : Budget) (observedMs : Nat) : Prop :=
  observedMs ≤ b.maxMs

theorem budgetMet_eq_true_iff (b : Budget) (observedMs : Nat) :
    budgetMet b observedMs = true ↔ BudgetMet b observedMs := by
  simp [budgetMet, BudgetMet]

end Architecture
```

For a JSON-visible field: add `budgets : List Budget := []` to `Architecture`, validate scenario references, add an optional `requireBudgets` policy flag if needed, add the strict validator entry and schema property, add a fixture and schema assertion, and add accept/reject tests.

## Definition of done

- [ ] New `Architecture` fields have defaults; existing witnesses typecheck.
- [ ] Kernel changes include consistency, independence, audit, and docs.
- [ ] New checks are decidable, tested with accept and reject cases, and have a reflection theorem or a stated gap.
- [ ] New policy checks have a flag, `PolicyViolation`, waiver rule/subjects, preset decision, and tests.
- [ ] JSON changes update strict validators, default templates, schemas, report schemas if needed, fixtures, `check_schemas.py`, and docs.
- [ ] Every new module is imported from `Architecture.lean`.
- [ ] `python3 scripts/check_extension.py .`, `python3 scripts/check_schemas.py`, and `./scripts/verify.sh` pass.
- [ ] Docs state what is checked and what remains outside the guarantee.
