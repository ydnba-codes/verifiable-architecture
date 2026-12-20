# Consistency and Independence

Two metalogical properties are proved for the kernel: **consistency**, a model
of all ten axioms exists, and **independence**, none of the ten axioms is
derivable from the other nine. Both results are stated for the `Architecture`
carrier and `WellFormed` predicate in [The Kernel Axioms](01-axioms.md).
Additional model layers are checked by validation and policy and do not enter
these theorems.

## Consistency

```lean
theorem kernel_consistent : ∃ A : Architecture, WellFormed A
theorem kernel_consistent_no_violations :
    ∃ A : Architecture, WellFormed A ∧ kernelViolations A = []
```

The witness is `baseArchitecture` (`Architecture/Kernel/Witness.lean`):

- components `web` and `orders`, owned by `team-web` and `team-orders`;
- required port `web.orders.req`, provided port `orders.api.prov`, and
  synchronous connector `web-to-orders`;
- store `orders.db`, owned by `orders`, written and read only by `orders`;
- deployment unit `prod-cluster`, with both components placed in it;
- critical goal `checkout-correctness`, owned by `team-orders`;
- scenario `checkout-latency`, fitness function `ff-checkout-latency`, and a
  passing assessment from declared source `ci-checkout` at `modelVersion := 1`,
  recorded at `50`, expiring at `200`, with `observed := 120`, at `asOf := 100`;
- decision `d-sync-checkout`, owned by `team-orders`;
- declared principals, `evidenceSources`, `modelVersion`, and `asOf`.

Consistency is proved by finite reduction:

```lean
theorem baseArchitecture_wellFormed : WellFormed baseArchitecture
theorem baseArchitecture_no_violations : kernelViolations baseArchitecture = []
```

Exhibiting a concrete finite `A` and a proof of `WellFormed A` establishes
consistency relative to Lean's logic: if the ten axioms derived a contradiction,
instantiating them with `baseArchitecture` would derive one in Lean. The proofs
use kernel-checked reduction (`decide`), not compiled evaluation, and the
library contains no project-specific Lean `axiom` or `sorry`.

### Non-vacuity

A consistency proof would be weak if satisfaction were trivial. `substantive`
explicitly rejects the empty record, and the executable checks can fail as well
as pass:

- `empty_reports_substantive` and `emptyArchitecture_not_ok` show the empty
  record fails `substantive` and `archOk`;
- `baseArchitecture` passes validation (`base_architecture_valid`) and the
  minimal gate (`base_minimal_gate_accepted`), but the standard gate rejects it
  for a missing decision record (`base_standard_gate_rejected`,
  `base_standard_missing_record`);
- `verifiedArchitecture` passes validation and the strict gate
  (`verifiedArchitecture_valid`, `verifiedArchitecture_strict_accepted`);
- `staleAssessmentArchitecture` is flagged as `.invalidProvenance`, leaves its
  goal unverified, and makes `archOk = false` (`staleAssessment_validation_problem`,
  `staleAssessment_ignored`, `staleAssessment_not_ok`).

## Independence

An axiom is independent when some architecture satisfies every other kernel
axiom while falsifying it:

```lean
def Independent (ax : KernelAxiom) : Prop :=
  ∃ A : Architecture,
    (∀ b ∈ kernelAxioms, b ≠ ax → Holds b A) ∧ ¬ Holds ax A
```

The executable witness predicate is characterized by its reflection theorem:

```lean
def checkAllExcept (ax : KernelAxiom) (A : Architecture) : Bool :=
  (kernelAxioms.filter (fun b => b != ax)).all (fun b => checkAxiom b A)

def isIndependenceWitness (ax : KernelAxiom) (A : Architecture) : Bool :=
  checkAllExcept ax A && !checkAxiom ax A

theorem isIndependenceWitness_iff (ax : KernelAxiom) (A : Architecture) :
    isIndependenceWitness ax A = true ↔
      (∀ b ∈ kernelAxioms, b ≠ ax → Holds b A) ∧ ¬ Holds ax A
```

Each witness is checked by `decide`, yielding one theorem per axiom
(`independent_uniqueIds` through `independent_substantive`) through
`independent_of_witness`, and the results compose to:

```lean
theorem kernel_independent :
    ∀ ax ∈ kernelAxioms, Independent ax

theorem removing_any_axiom_enlarges_models (ax : KernelAxiom) (hax : ax ∈ kernelAxioms) :
    ∃ A : Architecture,
      (∀ b ∈ kernelAxioms, b ≠ ax → Holds b A) ∧ ¬ Holds ax A
```

### Witnesses

`broken*` witnesses are `baseArchitecture` with one controlled change;
`emptyArchitecture` is the empty record.

| Axiom | Witness | Construction | Why only the target axiom fails |
|---|---|---|---|
| `uniqueIds` | `brokenUniqueIds` | Append duplicate port `web.orders.req` | Port IDs repeat; lookups in other axioms still find the first, valid copy |
| `componentOwner` | `brokenComponentOwner` | Keep only the `orders` ownership entry | `web` has zero owners; components, ports, deployments, and goals are unchanged |
| `interfaceValidity` | `brokenInterfaceValidity` | Set connector server endpoint to `web.orders.req` | Endpoint exists but is `required`, not `provided`; other axioms ignore connector direction |
| `dataSovereignty` | `brokenDataSovereignty` | Append write `web -> orders.db` | A non-owner writes; no other axiom inspects writes |
| `deploymentTotal` | `brokenDeploymentTotal` | Keep only the `web` placement | `orders` is undeployed; no other axiom inspects placements |
| `goalOwner` | `brokenGoalOwner` | Empty `goalOwners` | The goal has no owner; scenario, fitness function, and assessment remain valid |
| `goalMeasurable` | `brokenGoalMeasurable` | Add an owned goal with no scenario | The new goal is unique and owned but ungrounded; existing coverage is untouched |
| `verificationGrounded` | `brokenVerificationGrounded` | Empty `fitnessFunctions` | The scenario has no verifier; goal, scenario, and assessment references remain valid |
| `decisionOwner` | `brokenDecisionOwner` | Add decision `d-new` without an owner | The new decision has zero owners; all other sorts are unchanged |
| `substantive` | `emptyArchitecture` | `{}` | Universal axioms hold vacuously; there are no components or goals |

For each row, `isIndependenceWitness <axiom> <witness> = true` is proved by
`decide`: the other nine `checkAxiom` tests return `true` and the target test
returns `false`.

### What independence means and does not mean

It means **no kernel axiom is redundant**: for every axiom, removing it strictly
enlarges the class of architectures admitted by the remaining nine. In the
standard model-theoretic reading, if the other nine implied `ax`, no model could
satisfy them and falsify `ax`.

It does **not** mean the axioms are conceptually unrelated or semantically
orthogonal. `uniqueIds` supports unambiguous interpretation of all other
predicates, ownership and deployment predicates share component references,
and goal and verification predicates form a traceability chain. Independence is
a proof-theoretic fact about derivability in the fixed `Holds` system, not a
claim that the axioms describe independent concerns.

It also does **not** establish that ten axioms are the smallest possible
foundation or that they are sufficient for every architectural property.
Consistency plus independence says the axiom set is jointly satisfiable and
non-redundant; sufficiency is relative to the purpose of structural
well-formedness, ownership, data sovereignty, deployment grounding, and
traceability from goals to verification. Stronger claims require additional
definitions and theorems.

### Additional layers and the kernel result

The ten predicates quantify the core carrier fields listed in
[The Kernel Axioms](01-axioms.md). Additional fields (governance, modules,
contracts, deployment domains, security, thresholds, provenance, and trade-study
data) are defaulted in the kernel witnesses and checked separately by
validation, evidence semantics, and policy profiles. In particular,
`PolicyProfile.strict` is configuration, not an axiom. The `broken*` and empty
witnesses are rejected by `architectureValidationProblems`, which includes
kernel violations, while `baseArchitecture` passes validation but not the
standard policy gate; these witnesses are models of the nine remaining kernel
axioms only. Adding or changing checks on additional fields leaves `Holds`,
`WellFormed`, the consistency witness, and the independence witnesses
unchanged. Promoting a layer constraint to `KernelAxiom` would create a new
theory requiring new consistency and independence proofs.

See [Soundness and Limits](03-soundness-and-limits.md) for what the validation
and gate theorems guarantee, and [Evidence and Trade-offs](04-evidence-and-tradeoffs.md)
for the semantic checks.
