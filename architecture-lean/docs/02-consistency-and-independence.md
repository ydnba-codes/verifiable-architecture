# Consistency and Independence

The kernel has two metalogical results. A model of all ten axioms exists (consistency). No axiom is derivable from the other nine (independence). Both concern `Architecture` and `WellFormed` from [Kernel Axioms](01-axioms.md). Additional layers are checked by validation and policy and do not enter these theorems.

## Consistency

```lean
theorem kernel_consistent : ∃ A : Architecture, WellFormed A
theorem kernel_consistent_no_violations :
    ∃ A : Architecture, WellFormed A ∧ kernelViolations A = []
```

The witness is `baseArchitecture` in `Architecture/Kernel/Witness.lean`:

- components `web` and `orders`, with owners `team-web` and `team-orders`
- required port `web.orders.req`, provided port `orders.api.prov`, synchronous connector `web-to-orders`
- store `orders.db`, owned by `orders`, written and read only by `orders`
- deployment unit `prod-cluster` containing both components
- critical goal `checkout-correctness`, owned by `team-orders`
- scenario `checkout-latency`, fitness function `ff-checkout-latency`, passing assessment from `ci-checkout` at `modelVersion := 1`, `recordedAt := 50`, `expiresAt := 200`, `observed := 120`, `observedUnit := "ms"`, at `asOf := 100`
- decision `d-sync-checkout`, owned by `team-orders`
- principals, evidence source, model version, and `asOf`

Consistency is proved by finite reduction:

```lean
theorem baseArchitecture_wellFormed : WellFormed baseArchitecture
theorem baseArchitecture_no_violations : kernelViolations baseArchitecture = []
```

A concrete `A` with `WellFormed A` establishes consistency relative to Lean's logic. The proofs use kernel-checked reduction (`decide`), not compiled evaluation. The library has no project-specific Lean `axiom` or `sorry`.

### Non-vacuity

`substantive` rejects the empty record, and checks fail as well as pass:

- `empty_reports_substantive` and `emptyArchitecture_not_ok`: empty record fails `substantive` and `archOk`
- `baseArchitecture` passes validation and the minimal gate; the standard gate rejects it for a missing decision record (`base_standard_gate_rejected`, `base_standard_missing_record`)
- `verifiedArchitecture` passes validation and the strict gate (`verifiedArchitecture_valid`, `verifiedArchitecture_strict_accepted`)
- `staleAssessmentArchitecture` gets `.invalidProvenance`, leaves its goal unverified, and fails `archOk`

## Independence

An axiom is independent when some architecture satisfies every other kernel axiom and fails it:

```lean
def Independent (ax : KernelAxiom) : Prop :=
  ∃ A : Architecture,
    (∀ b ∈ kernelAxioms, b ≠ ax → Holds b A) ∧ ¬ Holds ax A
```

The executable witness predicate is reflected by `isIndependenceWitness_iff`:

```lean
def checkAllExcept (ax : KernelAxiom) (A : Architecture) : Bool :=
  (kernelAxioms.filter (fun b => b != ax)).all (fun b => checkAxiom b A)

def isIndependenceWitness (ax : KernelAxiom) (A : Architecture) : Bool :=
  checkAllExcept ax A && !checkAxiom ax A

theorem isIndependenceWitness_iff (ax : KernelAxiom) (A : Architecture) :
    isIndependenceWitness ax A = true ↔
      (∀ b ∈ kernelAxioms, b ≠ ax → Holds b A) ∧ ¬ Holds ax A
```

Each witness is checked by `decide`, giving one theorem per axiom (`independent_uniqueIds` through `independent_substantive`). The combined result:

```lean
theorem kernel_independent :
    ∀ ax ∈ kernelAxioms, Independent ax

theorem removing_any_axiom_enlarges_models
    (ax : KernelAxiom) (hax : ax ∈ kernelAxioms) :
    ∃ A : Architecture,
      (∀ b ∈ kernelAxioms, b ≠ ax → Holds b A) ∧ ¬ Holds ax A
```

### Witnesses

Each `broken*` witness is `baseArchitecture` with one change. `emptyArchitecture` is `{}`.

| Axiom | Witness | Change | Only failed axiom |
|---|---|---|---|
| `uniqueIds` | `brokenUniqueIds` | Append duplicate port `web.orders.req` | Duplicate port ID; other checks use the first copy |
| `componentOwner` | `brokenComponentOwner` | Keep only the `orders` ownership entry | `web` has no owner |
| `interfaceValidity` | `brokenInterfaceValidity` | Set connector server to `web.orders.req` | Endpoint exists but is required, not provided |
| `dataSovereignty` | `brokenDataSovereignty` | Append write `web -> orders.db` | Non-owner writes |
| `deploymentTotal` | `brokenDeploymentTotal` | Keep only the `web` placement | `orders` is not placed |
| `goalOwner` | `brokenGoalOwner` | Empty `goalOwners` | Goal has no owner |
| `goalMeasurable` | `brokenGoalMeasurable` | Add an owned goal with no scenario | New goal has no scenario |
| `verificationGrounded` | `brokenVerificationGrounded` | Empty `fitnessFunctions` | Scenario has no fitness function |
| `decisionOwner` | `brokenDecisionOwner` | Add decision `d-new` without owner | New decision has no owner |
| `substantive` | `emptyArchitecture` | `{}` | Universal axioms hold vacuously; no components or goals |

For each row, `isIndependenceWitness <axiom> <witness> = true` is proved by `decide`.

### Reading independence

Independence means no kernel axiom is redundant. Removing any axiom admits more architectures. In model-theoretic terms, if the other nine implied `ax`, no model could satisfy them and falsify `ax`.

It does not mean the axioms are conceptually unrelated. `uniqueIds` supports interpretation of the other predicates, ownership and deployment share component references, and goal and verification predicates form a traceability chain. The result is about derivability in the fixed `Holds` system.

It also does not show that ten axioms are minimal or sufficient for every architectural property. Consistency and independence show joint satisfiability and non-redundancy.

### Additional layers

The ten predicates range over the core carrier fields in [Kernel Axioms](01-axioms.md). Additional fields are defaulted in the kernel witnesses and checked by validation, evidence semantics, and policy profiles. `PolicyProfile.strict` is configuration, not an axiom. `architectureValidationProblems` rejects the `broken*` and empty witnesses because it includes kernel violations. `baseArchitecture` passes validation but not the standard policy gate. Adding checks on additional fields leaves `Holds`, `WellFormed`, and the consistency and independence witnesses unchanged. Promoting a layer constraint to `KernelAxiom` requires new consistency and independence proofs.

See [Soundness and Limits](03-soundness-and-limits.md) and [Evidence and Trade-offs](04-evidence-and-tradeoffs.md).
