# Extending the Library

The model is meant to grow. A team may need a new entity, a new policy rule, a new check over existing data, or, rarely, a new kernel axiom. This guide walks through those changes and explains which parts of the repository need to move together.

The short rule is that a feature is not finished when the Lean function compiles. It is finished when the model, the check or proof, the JSON boundary, the schemas, the fixtures, and the docs agree with each other.

## Choose where the change belongs

Start by asking what kind of rule you are adding. If the rule must hold for every architecture that the kernel accepts, it belongs in `Architecture/Kernel/Axioms.lean` as a new `KernelAxiom` constructor. Kernel changes are expensive because they require new consistency and independence proofs, so most ideas should not go there.

If the rule is about a new kind of entity or metadata, add a type and a defaulted field in `Architecture/Kernel/Syntax.lean`. Validation can check references and duplicates. A domain module can compute something from the field. Policy can decide whether the rule is optional.

If the rule is a finite check over existing data, put it in the module under `Architecture/Semantics/` that owns that domain. Add an independent specification under `Architecture/Specs/` that uses only model fields and logical connectives, then prove the executable function agrees with it. The existing spec modules for evidence, contracts, quantitative checks, governance, deployment, security, weighted analysis, runtime reconciliation, module policy, validation problems, policy violations and gate acceptance, information flow (`Specs/InformationFlow.lean`), protocols (`Specs/Protocols.lean`), refinement (`Specs/Refinement.lean`), conformance (`Specs/Conformance.lean`), and attestation (`Specs/Attestation.lean`) show the pattern (`FirstWhere` and `FirstMatch` in `Specs/Common.lean` handle first-match lookups). If a full specification is not practical yet, write a total function and add concrete accept and reject examples, and clearly mark the gap.

If the rule is an opt-in requirement, it belongs in `Policy.lean`. Add a field to `PolicyProfile` with a default, add a `PolicyViolation` constructor, and decide whether `PolicyProfile.strict` should enable it. A policy rule should be data and a finite check, not a new axiom.

If the change affects JSON or the command line, update `Architecture/IO/Json.lean`, `CheckMain.lean`, and the schemas. JSON changes are user-facing API changes even when the Lean type still compiles.

## What the extension checker expects

Run `python3 scripts/check_extension.py .` from `architecture-lean/` after a change. It checks the invariants that are easy to break: no forbidden proof shortcuts such as `sorry` or `native_decide`; every `Architecture` field has a default; the `KernelAxiom` constructors, `kernelAxioms` list, `checkAxiom` cases, and `KernelAxiom.label` cases agree; consistency and independence theorems exist; every module under `Architecture/` is imported from `Architecture.lean`; top-level schema properties match the structure fields; and every fixture is referenced by the verification scripts.

The full `./scripts/verify.sh` adds the doc link check, build, sorry-warning gate, axiom audit, demo, the independent schema and CLI checks in `scripts/check_schemas.py`, and a few smoke tests.

## Adding a field to the model

Suppose you want to add a list of budgets, one per scenario. Add a `Budget` structure in `Syntax.lean` with the fields you need and derive `DecidableEq`, `Repr`, `Inhabited`, `ToJson`, and `FromJson`. Then append `budgets : List Budget := []` to `Architecture`. The default matters. Existing witnesses and example records must remain valid `Architecture` values without edits.

Next, decide what validation means for a budget. If each budget names a scenario, add a dangling-reference check in `architectureValidationProblems`. If duplicate budgets are nonsense, add a duplicate check. If there is a local constraint, such as `maxMs > 0`, add an `invalidConstraint` problem.

Then add the domain behavior in a semantics module. A simple budget check might compare an observed measurement from `Assessment.observed` with `Budget.maxMs`. The function should be total and decidable. If you can state the check as a `Prop`, write that proposition and an `iff` theorem. If the check is more involved, add positive and negative `decide` examples first.

Now update the JSON boundary. `Architecture/IO/Json.lean` has strict key validators for architectures, trade studies, policies, baselines, and observations. Add `"budgets"` to the architecture field validator with an array-of-objects check for `Budget`. If `Budget` has optional fields, add a template to `normalizeArchitectureFields` so omitted optional values are filled before decoding.

Update the closed schema in `schema/architecture.schema.json`. Add the top-level property for `budgets`, define the item shape with `additionalProperties: false`, and add any required fields. If the field is optional at the top level, include a default or leave it out of `required`. Update `schema/README.md` if the shape introduces a new optional-field rule.

Add a fixture under `examples/` that exercises the field, and add assertions to `scripts/check_schemas.py` or `scripts/verify.sh`. If the change affects CLI reports, update the report schema and the CLI envelope code in `CheckMain.lean`.

Finally, update the docs. Add the field and its behavior to this guide if it changes the extension workflow. Update [JSON, CLI, and Policy](06-json-cli-policy.md) and [API Reference](07-api-reference.md) for new symbols. Update [Soundness and Limits](03-soundness-and-limits.md) if the new check is tested but not reflected.

## Adding a check or analysis

A check starts with a clear yes-or-no question. Write the executable function first. Make it total. List recursion and structural recursion are easy to reason about; `partial` functions are not allowed in proofs.

If you can write the intended meaning as a proposition, do that next. For example:

```lean
def budgetOk (b : Budget) (observedMs : Nat) : Bool :=
  observedMs <= b.maxMs

def BudgetOk (b : Budget) (observedMs : Nat) : Prop :=
  observedMs ≤ b.maxMs

theorem budgetOk_eq_true_iff (b : Budget) (observedMs : Nat) :
    budgetOk b observedMs = true ↔ BudgetOk b observedMs := by
  simp [budgetOk, BudgetOk]
```

Then write examples that pass and examples that fail. A check with only a happy-path example is not tested. Decide where the result belongs. A structural failure usually becomes a `ValidationProblem`. An observation about a goal or evidence usually becomes an `Issue`. A configurable rule becomes a `PolicyViolation`. A trade-study fact goes into `TradeReport` when it has a clear consumer.

Do not call a check verified unless you can point to its theorem and assumptions. If the check is only covered by examples, say that in the docs and in the commit message.

## Adding a policy rule

Policy rules are the easiest part of the model to extend. Add a boolean field to `PolicyProfile` with a default of `false`, unless the rule belongs in an existing preset. Add a constructor to `PolicyViolation`, a rule string in `policyViolationRule`, and the subjects it attaches to in `policyViolationSubjects`. Those strings and subjects are what waivers match against.

Wire the check into `rawPolicyViolations` behind the new flag. If the rule applies only when some metadata exists, keep the existing conditional pattern. If the rule needs coverage metadata, add a `coverageCheck` so the report can say that metadata is missing rather than silently passing. Add a matching disjunct to `RawPolicyViolationSpec` in `Architecture/Specs/Policy.lean` and extend `mem_rawPolicyViolations_iff` so the new finding keeps a declarative specification. If the rule affects a new report field or gate condition, update the corresponding specification and reflection theorem as well.

Decide whether `PolicyProfile.standard` or `PolicyProfile.strict` should enable the rule. If the rule belongs in the strongest verified tier, enable it in `PolicyProfile.verified` instead (see `Semantics/Policy.lean`: `verified` is `strict` plus `requireInformationFlow`, `requireProtocolSafety`, and `requireCryptographicAttestation`, and it is what the `--verified` CLI preset selects). Update the preset tests in `Architecture/Examples/Assurance.lean` or add new ones. Add a CLI test in `scripts/check_schemas.py` if the behavior is visible from JSON. If the rule should be waivable, check that `waiverApplies` can match it and add a test where a waiver suppresses the finding and another where an expired or mismatched waiver does not.

## Adding a kernel axiom

A kernel axiom changes the universal contract. Every existing architecture now has to satisfy the new rule. The work is larger than it looks because every old witness in the independence proof must still satisfy all the other axioms.

Add a constructor to `KernelAxiom`, a predicate function, a case in `checkAxiom`, an entry in `kernelAxioms`, and a label in `KernelAxiom.label`. Make sure `Holds` still reduces to `checkAxiom`. Update `baseArchitecture` or provide a new witness so that `baseArchitecture_wellFormed` and `kernel_consistent` still hold.

Then build an independence witness. It should satisfy every axiom except the new one. Often you can start from `baseArchitecture` and break just the new rule. Add `independent_<name>` and update the case split in `kernel_independent`. Check every existing independence witness too; adding an axiom can make an old witness fail the new rule, which breaks its theorem.

Update `scripts/AxiomAudit.lean` with the new theorem. Update [Kernel Axioms](01-axioms.md), [Consistency and Independence](02-consistency-and-independence.md), and [API Reference](07-api-reference.md). Run `python3 scripts/check_extension.py .` and `./scripts/verify.sh`.

If the rule feels like a team preference, such as requiring decision records or forbidding self-connectors, it probably belongs in policy instead. Kernel axioms are for the structural contract that every architecture must satisfy.

## A worked example: checking budgets

A small worked example helps show how the layers line up. Suppose the model already has `ScenarioThreshold`, which compares an integer target to a measured value. A new `Budget` could reuse the same pattern: a scenario, a maximum value, and a unit.

In `Syntax.lean`, define `Budget` with `scenario : Id`, `maxMs : Nat`, and `unit : Id`. Add `budgets : List Budget := []` to `Architecture`. In `Validation.lean`, add a dangling-reference check for each budget's scenario and a duplicate check if you want one budget per scenario. In `Quantitative.lean`, write a function that checks provenance-valid passing assessments for that scenario and compares `observed` against `maxMs`, reporting missing values, missing units, unit mismatches, and budget violations. State the intended property and prove an `iff` theorem if the function is simple enough; otherwise add `decide` tests.

In `Json.lean`, add `"budgets"` to the strict architecture field validator and any optional-field template. In `architecture.schema.json`, add the property and a closed item schema. If the budget list is optional, it defaults to empty. Add an example to the fixtures and test both an accepted and a rejected case in `scripts/check_schemas.py`. Update the docs and run the full verification suite.

That workflow is the general pattern. The names change, but the order stays the same: carrier, validation, semantics, JSON, schema, tests, docs.

## Adding a carrier relation

Some rules are not predicates over one model but relations between two: a refinement map, a migration plan, or a spec-versus-extracted comparison. The library has three worked carriers for this. `Architecture/Semantics/Refinement.lean` pairs a `RefinementMap` with issue families and a boolean verdict (`refines`, `safeMigrationStep`); `Architecture/Semantics/Conformance.lean` pairs a spec architecture with an extracted one (`conforms`, `conformanceReport`); `Architecture/Semantics/Protocols.lean` and `Architecture/Semantics/InformationFlow.lean` show the reachability-carrier pattern (`expandSync`/`SyncReachesIn`, `expandFlow`/`FlowReachesIn`).

When you add a relation of this shape, follow that carrier pattern: a mapping or witness type, a total issue-collecting function, a boolean verdict, positive and negative witnesses with `decide` theorems, and a declarative relation under `Architecture/Specs/` with the `iff` theorem and, where reachability is involved, a bounded-search completeness lemma. If the new relation can also be compiled downward, extend `Architecture/Codegen/Emit.lean` with an `EmitTarget` constructor and prove that the emitted artifacts carry the relation-relevant annotations (see `emit_all_k8s_network_policies` and `emit_all_sql_store_sovereignty` for the pattern). If extracted facts should be checked against it, extend `Architecture/Semantics/Conformance.lean` and the `check-conformance` path instead.

## Deep dives for each layer

The heavy mathematical machinery is documented in four chapters written alongside the code. When you touch a layer, read and, if the workflow changes, update its chapter: [Mathematical Foundations](09-mathematical-foundations.md) for specs, reflection, and bounded-search completeness; [Information Flow, Protocols, and Evolution](10-information-flow-protocols-and-evolution.md) for `InformationFlow.lean`, `Protocols.lean`, and `Refinement.lean`; [Cryptography, Codegen, and Conformance](11-cryptography-codegen-and-conformance.md) for `Attestation.lean`, `Sha256.lean`, `Emit.lean`, and `Conformance.lean`; and [Synthesizer and Architecture Walkthrough](12-synthesizer-and-architecture-walkthrough.md) for the `tools/extractors/` and `tools/synthesizer/` loop around `architecture-check`.

## Definition of done

Before you open a pull request, check that new `Architecture` fields have defaults and that existing witnesses still typecheck. If you changed the kernel, make sure the consistency proof, independence witnesses, evaluation axioms, and docs are updated together. If you added a check, make sure it is total, tested with both outcomes, and documented as proved or only tested. If you added a policy rule, make sure it has a flag, a violation constructor, a rule string, subjects for waivers, a preset decision (`standard`, `strict`, and `PolicyProfile.verified` where it belongs), and tests. If you added a carrier relation, make sure the `Specs` specification, the `iff` theorem, the accept/reject witnesses, and — where applicable — `Emit.lean` (an emit target that carries the relation) and `Conformance.lean` (extracted-fact checking) are updated together. If you changed JSON or CLI behavior, make sure the strict validators, default templates, schemas, fixtures, schema tests, and docs all match. If you changed the external tools, run their tests too: `python3 tools/extractors/test_extractors.py` and `python3 tools/synthesizer/test_synthesizer.py`.

Run `python3 scripts/check_extension.py .`, `python3 scripts/check_schemas.py`, and `./scripts/verify.sh`. When those pass and the docs describe both the new behavior and its boundary — including the relevant deep-dive chapter (`09`–`12`) if it covers the layer you touched — the change is ready for review.
