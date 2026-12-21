# Consistency and Independence

When you define a set of rules, two questions come up before you trust the rules. Is there at least one object that follows all of them? And does any rule follow from the others, so that it adds nothing? In logic these are called consistency and independence.

The ten kernel axioms in this library have machine-checked answers to both questions. Consistency says a model exists. Independence says removing any one axiom admits more models than keeping all ten. Neither result says the model is complete or that the axioms are the only way to describe software architecture.

## Consistency: at least one model exists

The consistency theorem is short:

```lean
theorem kernel_consistent : ∃ A : Architecture, WellFormed A
```

The proof uses a witness called `baseArchitecture`. It is a small architecture with two components, `web` and `orders`, each owned by a team principal. `web` requires a port called `web.orders.req`. `orders` provides `orders.api.prov`. A synchronous connector called `web-to-orders` joins them.

The data part is equally small. There is one store, `orders.db`, owned by `orders`. `orders` is the only component that writes to it and reads from it. Both components are placed in a deployment unit called `prod-cluster`.

A goal called `checkout-correctness` is marked critical and owned by `team-orders`. It has one scenario, `checkout-latency`, and one fitness function, `ff-checkout-latency`. An assessment from the declared source `ci-checkout` records a passing result at model version `1`, recorded at time `50`, expiring at time `200`, with an observed value of `120` and observed unit `ms`, checked at `asOf` time `100`.

There is one decision, `d-sync-checkout`, owned by `team-orders`. The model also declares the principals, evidence source, model version, and time needed by the evidence and policy layers.

Lean checks that this record satisfies all ten axioms by reduction:

```lean
theorem baseArchitecture_wellFormed : WellFormed baseArchitecture
theorem baseArchitecture_no_violations : kernelViolations baseArchitecture = []
```

The proof uses `decide`, which reduces the finite checks in the kernel. It does not rely on compiled evaluation. The library has no project-specific Lean `axiom`, and no `sorry`.

### The empty model is rejected

A consistency proof is weak if the empty object satisfies everything vacuously. The `substantive` axiom prevents that. The empty record fails `substantive`, fails `archOk`, and is reported by `diagnosticIssues` through `empty_reports_substantive` and `emptyArchitecture_not_ok`.

The examples also show that the checks can fail for real reasons. `baseArchitecture` passes validation and the minimal gate, but the standard gate rejects it because it has no decision record. `verifiedArchitecture` passes validation and the strict gate. `staleAssessmentArchitecture` gets an invalid-provenance problem, leaves its goal unverified, and fails `archOk`. These facts are all checked by `decide` in the example modules.

## Independence: no rule is redundant

Independence is a statement about derivability. An axiom `ax` is independent when some model satisfies every other kernel axiom and fails `ax`. If the other nine axioms implied `ax`, no such model could exist.

The Lean definition is:

```lean
def Independent (ax : KernelAxiom) : Prop :=
  ∃ A : Architecture,
    (∀ b ∈ kernelAxioms, b ≠ ax → Holds b A) ∧ ¬ Holds ax A
```

For each axiom, the library builds a witness by changing one part of `baseArchitecture`. The executable predicate `isIndependenceWitness` checks that exactly the target axiom fails, and `isIndependenceWitness_iff` relates it to the proposition. Each witness is proved by `decide`. The individual theorems are named `independent_uniqueIds`, `independent_componentOwner`, and so on through `independent_substantive`. They combine into `kernel_independent`, and a general theorem called `removing_any_axiom_enlarges_models` states that removing any axiom admits a model that the full set rejects.

Here is what each witness does.

For `uniqueIds`, the witness appends a duplicate `web.orders.req` port. The duplicate breaks uniqueness, while other checks that look up a port still find the first valid one.

For `componentOwner`, the witness keeps only the `orders` ownership entry. Component `web` is left without an owner. The rest of the model is unchanged.

For `interfaceValidity`, the witness points the connector's server endpoint at `web.orders.req`. That port exists, but it is required rather than provided. Other axioms ignore connector direction.

For `dataSovereignty`, the witness adds a write from `web` to `orders.db`. The writer is a declared component and the store exists, but `web` does not own the store.

For `deploymentTotal`, the witness keeps only the placement for `web`. Component `orders` is no longer placed anywhere.

For `goalOwner`, the witness empties `goalOwners`. The goal, scenario, fitness function, and assessment are still valid references.

For `goalMeasurable`, the witness adds a new owned goal with no scenario. The goal is unique and owned, but it has no measurable scenario.

For `verificationGrounded`, the witness empties `fitnessFunctions`. The scenario still exists, and the assessment still references it, but there is no fitness function connecting the scenario to a verification mechanism.

For `decisionOwner`, the witness adds a decision without an owner. All other sorts stay intact.

For `substantive`, the witness is the empty record. The universal axioms hold vacuously because there are no components, owners, goals, or references to check.

## What independence does and does not say

Independence means no kernel axiom is logically redundant relative to the others. Every one of the ten rules has a model that fails it while satisfying the rest. In model-theoretic terms, if the other nine implied an axiom, that model could not exist.

It does not mean the rules talk about unrelated topics. `uniqueIds` supports the meaning of every reference-based predicate. Ownership and deployment both mention components. Goal, scenario, fitness-function, and assessment references form a traceability chain. Independence is a fact about derivability in this fixed system, not a claim that the concepts are independent in real architecture practice.

It also does not prove that ten is the smallest or best possible set of rules. Consistency and independence tell you the set is satisfiable and non-redundant. They do not tell you that it covers every property you care about. For example, the kernel does not require cross-owner reads to be forbidden, does not require decisions to exist, and does not connect components to real source code. Those decisions are left to policy, evidence, validation, and the optional layers.

## How the optional layers fit

The ten kernel axioms range over the core fields described in [The Kernel Axioms](01-axioms.md). Fields for modules, contracts, environments, security, thresholds, provenance, governance, and trade studies default to empty in the kernel witnesses. Validation and policy inspect those fields separately.

This separation is useful for two reasons. First, the kernel proof stays small enough to understand. Second, teams can turn policy checks on or off without changing the meaning of `WellFormed`. The strict profile enables many additional checks, but it is still a `PolicyProfile` value, not a new axiom.

The validation problem list includes kernel violations, so the witnesses that break a kernel axiom are also rejected by `architectureValid`. `baseArchitecture` passes validation but fails the standard policy gate because it lacks a decision record. If you want to promote an optional-layer rule into the kernel, you have to add a new `KernelAxiom` constructor, prove consistency with the larger set, and build fresh independence witnesses. The [Extending the Library](08-extending.md) guide walks through that process.

## Reading the rest of the docs

[The Kernel Axioms](01-axioms.md) defines the carrier and the ten rules. [Soundness and Limits](03-soundness-and-limits.md) explains which semantic checks have general reflection theorems and which are executable checks with examples. [Evidence and Trade-offs](04-evidence-and-tradeoffs.md) shows how the evidence and trade-study layers work on top of the same carrier.
