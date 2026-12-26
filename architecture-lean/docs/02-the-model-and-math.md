# 2. The Model & Kernel Math

How an architecture is encoded as a mathematical structure, what the ten universal axioms actually say, why they are consistent and non-redundant, and how one pigeonhole proof makes bounded graph search complete for arbitrary-length paths.

---

## The Carrier: A Finite Multi-Sorted Structure

In `Architecture/Kernel/Syntax.lean`, an `Architecture` is a plain Lean record of **47 fields**: 45 finite lists of typed records plus two natural numbers (`modelVersion` and `asOf`). Mathematically it is a finite multi-sorted structure:

$$\mathfrak{A} = (S_1, \dots, S_k;\; R_1, \dots, R_m;\; \text{modelVersion}, \text{asOf})$$

Identifiers (`abbrev Id := String`) are **sort-scoped**—`"orders"` can name both a component and a goal. Every field defaults to `[]`, `none`, or `0`, so `{}` is a legal Lean value (rejected later by the `substantive` axiom).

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

The 47 fields split cleanly into two rings:

```mermaid
flowchart TB
    subgraph Core["Kernel Core (18 fields — checked by the 10 universal axioms)"]
        K1["components, componentOwners, ports, connectors"]
        K2["stores, storeOwners, writes, reads"]
        K3["deploymentUnits, placements, componentArtifacts"]
        K4["goals, goalOwners, scenarios, fitnessFunctions, assessments"]
        K5["decisions, decisionOwners"]
    end

    subgraph Opt["Optional Layers (27 fields + 2 clock scalars — checked by validation & policy)"]
        O1["Modules: modules, layers, moduleLayers, moduleDependencies"]
        O2["Contracts & Protocols: portContracts, connectorProtocols"]
        O3["Deployment: environments, environmentUnits, failureDomains, unitDomains, replicaPolicies, separationRequirements"]
        O4["Security & IFC: trustZones, componentZones, dataClassifications, componentClearances, zoneGateways, declassifiers"]
        O5["Governance & Crypto: principals, decisionRecords, decisionLinks, lifecycle, migrations, waivers, scenarioThresholds, evidenceSources, attesters"]
        O6["Clock: modelVersion, asOf"]
    end

    Core --> Opt
```

**Closed-world assumption:** if an entity isn't in its list, it doesn't exist. Every quantifier ranges over a finite list, making every check total and decidable.

---

## The Ten Kernel Axioms

The kernel (`Architecture/Kernel/Axioms.lean`) stays small on purpose. It does *not* judge whether your design is fast, cheap, or secure—it enforces structural sanity and accountability before any team policy runs.

| Axiom | Formal Rule | What It Catches |
|---|---|---|
| `uniqueIds` | No duplicate IDs within each of the 9 core sorts | Shadowed components, ports, stores, or goals |
| `componentOwner` | $\forall c \in C,\; |\{e \in \text{Own}_C : e.\text{subject}=c\}| = 1 \;\land\; \text{dom}(\text{Own}_C) \subseteq C$ | Orphan or ambiguously owned components |
| `interfaceValidity` | Every port belongs to a component; every connector joins a `required` port to a `provided` port | Backwards connectors or dangling endpoints |
| `dataSovereignty` | Every store has 1 component owner; only the owner writes directly; reads target valid stores | Shared-database multi-writer coupling |
| `deploymentTotal` | Every component is placed in $\ge 1$ declared unit; all placements reference valid entities | Unplaced "paper-only" components |
| `goalOwner` | Bijective single-owner relation on `goals` | Goals nobody owns |
| `goalMeasurable` | Every goal has $\ge 1$ scenario; every scenario targets a declared goal | Unmeasurable wish-list goals |
| `verificationGrounded` | Every scenario has $\ge 1$ fitness function; all assessments reference declared scenarios | Scenarios with no verification mechanism |
| `decisionOwner` | Every declared decision has exactly 1 owner (0 decisions allowed) | Unowned architecture decisions |
| `substantive` | $C \neq \varnothing \;\land\; G \neq \varnothing$ | Empty models passing vacuously |

---

## Consistency & Mutual Independence

Before trusting a rule set, ask two metalogical questions: *can anything satisfy all ten rules?* and *is any rule redundant?*

- **Consistency** (`Kernel/Consistency.lean`): `kernel_consistent : ∃ A, WellFormed A`. Proved constructively with `baseArchitecture` (`web → orders → orders.db` with one goal, scenario, fitness function, and passing assessment), checked directly in Lean's kernel via `by decide`.
- **Independence** (`Kernel/Independence.lean`): `kernel_independent : ∀ ax ∈ kernelAxioms, Independent ax`. For each axiom, a dedicated mutation of `baseArchitecture` satisfies the other 9 and violates only the target—proving that removing *any* single axiom strictly admits more models (`removing_any_axiom_enlarges_models`).

| Target Axiom | Single-Axiom Countermodel (`Kernel/Independence.lean`) |
|---|---|
| `uniqueIds` | Duplicate port `web.orders.req` |
| `componentOwner` | Remove `web`'s owner entry |
| `interfaceValidity` | Point connector server to required port `web.orders.req` |
| `dataSovereignty` | Add write `(web, orders.db)` by non-owner |
| `deploymentTotal` | Remove placement for `orders` |
| `goalOwner` | Empty `goalOwners` |
| `goalMeasurable` | Add owned goal `audit-trail` with no scenario |
| `verificationGrounded` | Empty `fitnessFunctions` |
| `decisionOwner` | Add decision `d-new` with no owner |
| `substantive` | Empty record `{}` |

*What independence does not claim:* it is a theorem about logical derivability in this fixed system—not a claim that these ten rules are the only possible architecture axioms or that they are conceptually unrelated.

---

## Boolean Reflection (`Bool ↔ Prop`)

Executable checkers return `Bool` or `List Findings`. Specifications should be declarative `Prop` statements written directly over raw carrier fields. The library keeps them separate—executable code in `Architecture/Semantics/`, specs in `Architecture/Specs/`—and proves them equivalent:

```mermaid
flowchart LR
    Exec["Executable Function\n(Semantics/*.lean -> Bool / List)"]
    Spec["Independent Declarative Spec\n(Specs/*.lean -> Prop)"]
    Exec <-->|"Reflection Theorem\n(fn A = true <-> Spec A)"| Spec
```

```lean
theorem kernelOk_eq_true_iff (A : Architecture) :
    kernelOk A = true ↔ WellFormed A

theorem gateReport_accepted_iff_spec (P : PolicyProfile) (A : Architecture) :
    (gateReport P A).accepted = true ↔ GateAcceptedSpec P A
```

### Specifying First-Match Lookups Without Circularity

Executable lookups (`moduleLayerOf`, `portContractFor`, `clearanceFor`, `attesterFor`) use `List.find?`. To specify first-match behavior without calling `find?` inside the spec, `Specs/Common.lean` defines:

- `FirstWhere P xs a`: `xs` decomposes as `pre ++ a :: post` with `P a` and `∀ x ∈ pre, ¬ P x`.
- `FirstMatch P xs o`: either `o = some a ∧ FirstWhere P xs a`, or `o = none ∧ ∀ x ∈ xs, ¬ P x`.

`find?_eq_some_iff_firstWhere` and `find?_eq_none_iff_firstMatch` lift every lookup across the library cleanly into `Prop`.

---

## One Graph Proof, Three Unbounded Completeness Theorems

Three analyses run a bounded breadth-first search of depth $|V| + 1$:

1. **Module dependency cycles** (`Specs/Modules.lean`: `hasDependencyCycleFrom_iff_cycle`)
2. **Transitive information-flow leaks** (`Specs/InformationFlow.lean`: `ifcPolicyOk_eq_true_iff_nonInterference`)
3. **Synchronous call-graph deadlocks** (`Specs/Protocols.lean`: `hasSyncCycleFrom_iff_cycle`)

Why doesn't a depth-$|V|+1$ BFS miss a 500-hop cycle or leak? Because any walk longer than $|V|$ in a finite graph with $|V|$ vertices **must repeat a vertex**—and splicing out that repeated sub-loop strictly shortens the walk without losing reachability:

```mermaid
flowchart LR
    W["Arbitrary walk of length k\n(ReachesIn A k u v)"]
    List["Explicit node list\n(Walk A u nodes v)"]
    Loop["Repeated vertex x?\nSplice out loop x...x\n(exists_shorter_of_not_nodup)"]
    Simple["Simple walk (nodes'.Nodup)\n(exists_nodup_of_nonempty)"]
    PH["All nodes' in V (declared)\nPigeonhole: |nodes'| <= |V|\n(nodup_length_le_of_forall_mem)"]
    BFS["Caught by bounded BFS\ndepth <= |V| + 1"]

    W --> List --> Loop -->|"strong induction\non walk length"| Simple --> PH --> BFS
```

Under declared endpoints (`ModuleDependenciesDeclared`, `FlowEndpointsDeclared`, `SyncEndpointsDeclared`—all enforced by `architectureValid`), all three checkers are proved **sound and complete for walks of any length $k \in \mathbb{N}$**.

---

**Previous:** [1. Getting Started](01-getting-started.md) · **Next:** [3. Evidence, Trade-Offs & Policies](03-evidence-tradeoffs-and-policies.md)
