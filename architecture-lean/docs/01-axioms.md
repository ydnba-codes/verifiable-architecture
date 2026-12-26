# The Kernel Axioms

Think of an architecture description as a small mathematical object. It has a set of names, some relationships between those names, and a few rules that say what counts as a sensible description. In this library that object is called `Architecture`. The kernel axioms are the rules that every architecture must satisfy before any team policy or evidence check is applied.

The axioms are deliberately modest. They do not say that your architecture is good, secure, fast, or ready for production. They say that the description is well formed enough to reason about: names mean one thing, ownership is recorded, interfaces point the right way, data has a single writer, deployments are grounded, goals are traceable to verification, and the description is not empty.

## The carrier

An `Architecture` is a record of finite lists over identifiers. An identifier is a `String`, but in the docs we call it an `Id` so its role is clear. Every field has a default: lists start empty, optional values start as `none`, and numbers start at `0`. That means an empty record is a valid Lean value even though it fails the non-vacuity axiom.

```mermaid
erDiagram
    COMPONENT ||--|| OWNER : "componentOwners (1:1)"
    COMPONENT ||--o{ PORT : "owns"
    PORT ||--o{ CONNECTOR : "required -> provided"
    COMPONENT ||--o{ DATA_STORE : "storeOwners (1:1 writer)"
    COMPONENT }o--o{ DATA_STORE : "reads"
    COMPONENT }o--|{ DEPLOYMENT_UNIT : "placements (>=1)"
    GOAL ||--|| OWNER : "goalOwners (1:1)"
    GOAL ||--|{ SCENARIO : "measurable by (>=1)"
    SCENARIO ||--|{ FITNESS_FUNCTION : "verified by (>=1)"
    SCENARIO ||--o{ ASSESSMENT : "observed via"
    DECISION ||--|| OWNER : "decisionOwners (1:1)"
```

The core lists describe the parts most teams recognize immediately. `components` names the runtime or logical pieces. `componentOwners` maps each component to an owner. `ports` names the interfaces a component provides or requires. `connectors` joins a required port on a client to a provided port on a server, with a mode of `sync` or `async`.

Data gets its own small graph. `stores` names durable stores. `storeOwners` assigns each store to one component. `writes` records which component writes to which store, and `reads` records which component reads from which store. The model does not try to represent schemas, queries, or transactions. It represents ownership and direct access.

Deployment is similarly spare. `deploymentUnits` names places where components can run. `placements` says which component is placed in which unit. A separate list called `componentArtifacts` can record the expected version and digest for a component at runtime.

Goals connect intent to evidence. `goals` names outcomes with a priority of `critical`, `important`, or `optional`. `goalOwners` assigns an owner to each goal. `scenarios` attaches a measurable scenario to a goal. `fitnessFunctions` attaches a verification mechanism to a scenario. `assessments` records observed verdicts from a declared evidence source, with a version, timestamp, freshness window, and optional measurements.

Decisions have a name and an owner in the core. Additional lists hold principals, decision records, decision links, modules, layers, module assignments, dependencies, port contracts, environments, environment units, failure domains, unit-domain assignments, replica policies, separation requirements, trust zones, component zones, store classifications, component clearances, zone gateways, scenario thresholds, evidence sources, lifecycle records, migrations, and waivers. Trade studies add options, chosen options, goal weights, weighted option scores, and architecture variants.

All of these later fields default to empty lists. The kernel does not inspect most of them. They exist so that validation, evidence, policy, and trade analysis can work on the same carrier.

## The ten rules

The ten kernel axioms are grouped by the question they answer. Each axiom is a decidable Boolean predicate in Lean. None of them is a Lean `axiom` declaration. A theorem called `holds_iff_check` records that `Holds ax A` is exactly `checkAxiom ax A = true`.

### Names and ownership

`uniqueIds` says that identifiers do not repeat within each of nine core sorts: components, ports, connectors, stores, deployment units, goals, scenarios, fitness functions, and decisions. It does not say that an ID cannot appear in two different sorts. The string `orders` can name a component and a goal at the same time. It also does not cover identifiers in optional layers such as modules or security zones. Those duplicates are caught by validation instead.

`componentOwner` says two things. Every component has exactly one owner entry in `componentOwners`, and every ownership entry names a declared component. The axiom does not require the owner value to be a declared principal. That stronger rule is policy. It also does not say anything about whether the owner is competent or available.

`goalOwner` applies the same pattern to goals: each goal has exactly one owner, and each ownership entry points at a declared goal. `decisionOwner` does the same for decisions. A description can have zero decisions, because not every architecture needs a decision record. If a decision is declared, it needs one owner.

### Interfaces and data

`interfaceValidity` requires every port to belong to a declared component. It also requires every connector to join a required port on the client side to a provided port on the server side. That catches reversed connectors and dangling endpoints. It does not require the two ports to belong to different components, so self-connectors pass the kernel and can be rejected by policy. It does not check protocol compatibility, message shapes, or whether a shared database bypasses the connector.

`dataSovereignty` is the data rule. Each store has exactly one owner from `storeOwners`, and that owner is a declared component. Every write must be made by a declared component to a declared store that the writer owns. Every read must name a declared component and a declared store. The kernel does not forbid cross-owner reads. Those are reported as advisory `crossOwnerRead` issues and can be rejected by a strict policy. The axiom also does not model runtime access control, physical isolation, or transactions.

### Deployment

`deploymentTotal` says every component has at least one placement in a declared deployment unit, and every placement references a declared component and unit. This grounds the description in something deployable. It does not say that every unit hosts a component. It also does not check redundancy, failure-domain separation, replica counts, or environment coverage. Those checks live in the deployment layer and in policy.

### Goals and verification

`goalMeasurable` requires every goal to have at least one scenario and every scenario to name a declared goal. A goal without a scenario has no way to be observed. The axiom does not judge whether the scenario measures the right thing, and it does not require more than one scenario.

`verificationGrounded` connects the next link in the chain. Every scenario must have a fitness function, every fitness function must name a declared scenario, and every assessment must name a declared scenario. This prevents orphan verification records. It does not say that the fitness function is implemented, that a test has run, that an assessment is true, or that its source and timestamps are valid. Those are checked by evidence provenance and validation.

### Non-vacuity

`substantive` says the description has at least one component and at least one goal. Without this rule, the empty record would satisfy every universal axiom vacuously. It would also be vacuously aligned because it has no goals to fail. `substantive` closes that loophole.

This is the only axiom that explicitly forces content. A well-formed model has at least one component owner, one placement in a declared unit, one goal owner, one scenario, and one fitness function. It can still have zero decisions.

## Closed-world reading

The kernel reads the model as a closed world. If a list is empty, there are no entities of that sort. If a reference names something not in the corresponding list, the reference is invalid. Nothing is assumed about unlisted components, unknown stores, or future additions.

This is useful because it makes every check finite. It is also a limitation. If a real system has a component that you forgot to include in the JSON, the model cannot notice. The checker answers questions about the description you gave it, not about the system you did not describe.

## From executable checks to propositions

The executable check is tied to a proposition. `Holds ax A` is defined as `checkAxiom ax A = true`, and `WellFormed A` means every axiom in `kernelAxioms` holds. The key reflection theorem is:

```lean
theorem kernelOk_eq_true_iff (A : Architecture) :
    kernelOk A = true ↔ WellFormed A
```

There are also membership lemmas for the violation list. `ax ∈ kernelViolations A` holds exactly when `ax` is one of the ten axioms and does not hold for `A`. The empty list is equivalent to well-formedness.

Validation builds on the kernel without changing it. `architectureValidationProblems A` maps every kernel violation to a validation problem, then adds duplicate and dangling references and local constraint failures across the optional layers. Invalid evidence provenance is reported there too. `architectureValid A` is true exactly when that list is empty.

`checkArchitecture A` returns a `CheckedArchitecture` wrapper when validation succeeds. The wrapper carries a proof that its model has no validation problems. A theorem called `checkedArchitecture_kernelOk` extracts kernel well-formedness from any checked architecture. Trade studies have a parallel wrapper, `CheckedTradeStudy`, and a trade-study problem list.

Policy is separate from the kernel. A `PolicyProfile` is a record of flags and minimum counts. `policyViolations P A` runs the enabled checks over the model. `gateReport P A` combines validation, kernel status, alignment, invalid evidence, policy violations, and waivers into an acceptance decision. The theorem `gateReport_accepted_iff` states that acceptance means validation passed, `archOk` passed, and no unwaived policy violations remain. The strict profile does not add new kernel axioms.

## Where to go next

[Consistency and Independence](02-consistency-and-independence.md) explains the metalogical results about these ten rules and why they do not mean the axioms are conceptually unrelated. [Soundness and Limits](03-soundness-and-limits.md) lists the proved guarantees and the boundaries that remain outside the kernel. [Evidence and Trade-offs](04-evidence-and-tradeoffs.md) follows the evidence and trade layers from assessments to reports.
