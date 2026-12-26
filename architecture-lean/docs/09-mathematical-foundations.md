# Mathematical Foundations & Proof Architecture

This is the formal core of `verifiable-architecture`: what an `Architecture` actually is as a mathematical object, how Boolean checks are tied to logical propositions, why a bounded graph search catches *every* cycle and information leak regardless of length, and where the Trusted Computing Base stops.

Every Lean identifier below matches the exact name in `Architecture/Kernel/`, `Architecture/Semantics/`, and `Architecture/Specs/`.

---

## 1. The Carrier: A Finite Multi-Sorted Structure

In `Architecture/Kernel/Syntax.lean`, an `Architecture` is not a clever type-level DSL—it is a plain record of 47 finite lists and two natural numbers (`modelVersion`, `asOf`). Mathematically, it is a finite multi-sorted structure:

$$\mathfrak{A} = (S_1, \dots, S_k;\; R_1, \dots, R_m;\; \text{modelVersion}, \text{asOf})$$

Identifiers (`abbrev Id := String`) are **sort-scoped**: `"orders"` can name both a component and a goal. Every field has a default (`[]`, `none`, or `0`), so `{}` is a valid Lean value—it just fails the non-vacuity axiom (`substantive`).

```mermaid
flowchart TB
    subgraph Core["Core Kernel Sorts (18 fields)"]
        C["components & owners"]
        P["ports & connectors"]
        St["stores, owners, reads & writes"]
        D["deploymentUnits, placements & artifacts"]
        G["goals, scenarios, fitnessFunctions & assessments"]
        Dec["decisions & owners"]
    end

    subgraph Policy["Optional Relational Layers (27 fields)"]
        Mod["modules, layers & dependencies"]
        Con["portContracts & connectorProtocols"]
        Dep["environments, failureDomains, replicas & separation"]
        Sec["trustZones, clearances, classifications, gateways & declassifiers"]
        Gov["principals, decisionRecords/Links, lifecycle, migrations, waivers & attesters"]
        Qty["scenarioThresholds & evidenceSources"]
    end

    subgraph Time["Evaluation Clock (2 fields)"]
        T["modelVersion : Nat & asOf : Nat"]
    end

    Core --> Policy
    Time --> Core
    Time --> Policy
```

Two design choices fall straight out of this shape:

1. **Closed-world reading.** If a component, store, or evidence source isn't in its list, it doesn't exist. Every quantifier ranges over a finite list, which makes every check total and decidable.
2. **Kernel vs. policy split.** The ten kernel axioms only inspect the 18 core fields. Everything else lives in validation and `PolicyProfile`, so turning policy checks on or off never alters what `WellFormed` means.

---

## 2. Boolean Reflection (`Bool ↔ Prop`)

A checker you can run has to compute a `Bool` (or a `List` of findings). A specification a reviewer can trust should be a declarative `Prop` written directly over the model's fields.

The library keeps them separate and proves them equivalent:

```mermaid
flowchart LR
    Exec["Executable Checker\n(Semantics/*.lean → Bool / List)"]
    Spec["Declarative Spec\n(Specs/*.lean → Prop)"]
    Exec <-->|"Reflection Theorem\n(fn A = true ↔ Spec A)"| Spec
```

For example:

```lean
theorem kernelOk_eq_true_iff (A : Architecture) :
    kernelOk A = true ↔ WellFormed A

theorem gateReport_accepted_iff_spec (P : PolicyProfile) (A : Architecture) :
    (gateReport P A).accepted = true ↔ GateAcceptedSpec P A
```

### Handling First-Match Lookups Without Calling `List.find?`

Several relations map an ID to a value (a module's layer, a store's classification, a port's contract). Executable code uses `List.find?`, which returns the *first* matching entry. To specify that independently without circularly calling `find?` inside the spec, `Architecture/Specs/Common.lean` defines:

- `FirstWhere P xs a`: `xs` splits as `pre ++ a :: post` where `P a` holds and `∀ x ∈ pre, ¬ P x`.
- `FirstMatch P xs o`: either `o = some a ∧ FirstWhere P xs a`, or `o = none ∧ ∀ x ∈ xs, ¬ P x`.

Two helper theorems—`find?_eq_some_iff_firstWhere` and `find?_eq_none_iff_firstMatch`—bridge every lookup function in the library to its relational spec.

---

## 3. The Ten Kernel Axioms

Each axiom in `Architecture/Kernel/Axioms.lean` is a decidable Boolean predicate `checkAxiom ax A`, lifted to `Holds ax A := (checkAxiom ax A = true)`. `WellFormed A` means `∀ ax ∈ kernelAxioms, Holds ax A`.

| Axiom | Mathematical Statement | What It Prevents |
|---|---|---|
| `uniqueIds` | No duplicate IDs within each of the 9 core sorts | Ambiguous lookups and shadowed entities |
| `componentOwner` | $\forall c \in C,\; |\{e \in \text{Own}_C : e.\text{subject}=c\}| = 1 \;\land\; \text{dom}(\text{Own}_C) \subseteq C$ | Orphan or multiply-owned components |
| `interfaceValidity` | $\forall p \in P,\; p.\text{owner} \in C \;\land\; \forall k \in K,\; k.\text{client} \in P_{\text{req}} \land k.\text{server} \in P_{\text{prov}}$ | Dangling ports or backwards connectors |
| `dataSovereignty` | Every store has 1 component owner; writes only by owner; reads target declared stores | Shared-database multi-writer corruption |
| `deploymentTotal` | $\forall c \in C,\; \exists u \in U,\; (c, u) \in \text{Placements}$ (and all placements valid) | Unplaced "ghost" components |
| `goalOwner` | Bijective single-owner relation on `goals` | Unaccountable quality goals |
| `goalMeasurable` | $\forall g \in G,\; \exists s \in Sc,\; s.\text{goal}=g$ (and all scenarios valid) | Unmeasurable wish-list goals |
| `verificationGrounded` | Every scenario has $\ge 1$ fitness function; all assessments target declared scenarios | Scenarios with no way to verify them |
| `decisionOwner` | Every declared decision has exactly 1 owner (0 decisions allowed) | Unowned architecture decisions |
| `substantive` | $C \neq \varnothing \;\land\; G \neq \varnothing$ | Vacuously valid empty models |

### Consistency & Independence

Two metalogical theorems guard the axiom set itself:

- **Consistency** (`Kernel/Consistency.lean`): `kernel_consistent : ∃ A, WellFormed A`. Proved constructively using `baseArchitecture` (`web` → `orders` → `orders.db`) reduced directly in Lean's kernel via `by decide`.
- **Independence** (`Kernel/Independence.lean`): `kernel_independent : ∀ ax ∈ kernelAxioms, Independent ax`, meaning for every axiom there exists a model satisfying the other 9 while violating `ax`. Dropping *any* axiom strictly enlarges the set of admitted models (`removing_any_axiom_enlarges_models`).

| Target Axiom | Countermodel Mutation of `baseArchitecture` |
|---|---|
| `uniqueIds` | Duplicate port `web.orders.req` |
| `componentOwner` | Drop `web`'s owner entry |
| `interfaceValidity` | Point connector server to required port `web.orders.req` |
| `dataSovereignty` | Add write `(web, orders.db)` by non-owner |
| `deploymentTotal` | Remove placement for `orders` |
| `goalOwner` | Empty `goalOwners` |
| `goalMeasurable` | Add owned goal `audit-trail` with no scenario |
| `verificationGrounded` | Empty `fitnessFunctions` |
| `decisionOwner` | Add decision `d-new` with no owner |
| `substantive` | Empty record `{}` |

---

## 4. One Graph Proof, Three Completeness Theorems

Three different parts of the library run a bounded breadth-first search of depth $|V| + 1$:

1. **Module dependency cycles** (`Specs/Modules.lean`: `hasDependencyCycleFrom_iff_cycle`)
2. **Transitive information-flow leaks** (`Specs/InformationFlow.lean`: `ifcPolicyOk_eq_true_iff_nonInterference`)
3. **Synchronous call deadlocks** (`Specs/Protocols.lean`: `hasSyncCycleFrom_iff_cycle`)

A naive question: *what if there's a cycle or leak of length 500 in a 5-node architecture?* You never need to search past $|V| + 1$ steps. Here is the exact 4-step argument proved in Lean for all three graphs:

```mermaid
flowchart LR
    W["Any walk of arbitrary length k\n(ReachesIn A k u v)"]
    ToW["Convert to explicit node list\n(Walk A u nodes v)"]
    Cut["Repeated node x in nodes?\nSplice out loop x ... x\n(exists_shorter_of_not_nodup)"]
    Nodup["Simple walk with nodes'.Nodup\n(exists_nodup_of_nonempty)"]
    PH["All nodes' ∈ V (declared)\nPigeonhole: |nodes'| ≤ |V|\n(nodup_length_le_of_forall_mem)"]
    BFS["Found by bounded BFS\ndepth ≤ |V| + 1"]

    W --> ToW --> Cut -->|"strong induction\non length"| Nodup --> PH --> BFS
```

Why this matters:
- **Without** the declared-endpoints assumption (`ModuleDependenciesDeclared`, `FlowEndpointsDeclared`, `SyncEndpointsDeclared`), the checker still matches its exact bounded specification (`*_eq_true_iff`).
- **With** declared endpoints (which `architectureValid` guarantees), the pigeonhole lemma `nodup_length_le_of_forall_mem` proves the bounded BFS is **complete for walks of any natural-number length $k \in \mathbb{N}$**.

---

## 5. Evidence Logic & Order Theory of Trade Studies

### Provenance Filtering & Three-Valued Goal Logic

An assessment counts **only** when `assessmentProvenanceValid` holds:
1. `a.source ∈ A.evidenceSources`
2. `a.artifactVersion = A.modelVersion`
3. `a.recordedAt ≤ A.asOf` and (if `a.expiresAt = some e`) `A.asOf ≤ e`

Stale, future, or mismatched-version evidence is filtered out *before* scenarios are judged (`scenarioAssessments`) and surfaced in `invalidAssessments`.

For each scenario $s$ (over valid assessments only):

| `hasPass` | `hasFail` | Scenario Status |
|---|---|---|
| `true` | `false` | `ScenarioSatisfied` |
| `true` | `true` | `EvidenceConflict` (treated as failure) |
| `false` | `true` | Failed |
| `false` | `false` | Unverified |

A goal $g$ then reduces to a three-valued status (`goalStatus`):
- **`violated`** if *any* scenario for $g$ has a valid failure;
- **`satisfied`** if no scenario failed, $g$ has $\ge 1$ scenario, and every scenario is satisfied;
- **`unverified`** otherwise.

`Aligned A` means every declared goal is `satisfied`. `archOk A` equals `kernelOk A && allGoalsSatisfied A`, reflected by `archOk_eq_true_iff : archOk A = true ↔ WellFormed A ∧ Aligned A`. Note that `crossOwnerRead` appears in `diagnosticIssues` as advisory only unless `requireNoCrossOwnerReads` is enabled in policy.

### Pareto & Robust Interval Dominance

In `Tradeoffs.lean` and `Weighted.lean`, design options are compared by two strict partial orders:

1. **Boolean Pareto Dominance** (`Dominates S b w`):
   $$\bigl(\forall g \in G,\; g \in w.\text{satisfies} \Rightarrow g \in b.\text{satisfies}\bigr) \;\land\; \bigl(\exists g \in G,\; g \in b.\text{satisfies} \land g \notin w.\text{satisfies}\bigr)$$
   Irreflexive and transitive; ignores undeclared goal IDs (validation flags those separately).

2. **Conservative Interval Utility** (`Weighted.lean`):
   Each goal $g$ has weight $w_g \in \mathbb{N}$ and each option $o$ has score interval $[\ell_{o,g}, u_{o,g}]$.
   $$L(o) = \sum_{g \in G} \ell_{o,g} \cdot w_g, \qquad U(o) = \sum_{g \in G} u_{o,g} \cdot w_g$$
   Option $b$ **robustly dominates** $w$ (`robustlyDominates`) iff:
   $$b \neq w \;\land\; L(b) \ge U(w) \;\land\; U(b) > U(w)$$
   Even in the worst case for $b$ and best case for $w$, $b$ is at least as good—and strictly better at the top. Equal intervals or upper ties never falsely dominate.

---

## 6. Trusted Computing Base (TCB) & Axiom Audit

Know exactly what Lean proves vs. what is tested vs. what you still have to trust:

```mermaid
flowchart TB
    subgraph Kernel["Proved Inside Lean 4 Kernel (637 theorems, 0 sorry)"]
        K1["10 Kernel Axioms + Consistency & Independence"]
        K2["All 16 Semantic Domains ↔ Independent Specs"]
        K3["Unbounded Graph Completeness (Modules, IFC, Sync Cycles)"]
        K4["Meta-Theorems (Write Sovereignty, Safe Migrations, Gate Acceptance)"]
    end

    subgraph Boundary["Tested at the Boundary (510+ assertions)"]
        B1["JSON Strict Key Parsing & Default Merging (IO/Json.lean)"]
        B2["SHA-256 & HMAC-SHA256 NIST / RFC 4231 Runtime Vectors"]
        B3["CLI Envelopes, SARIF, Baselines & Exit Codes (CheckMain.lean)"]
        B4["Python Extractors & CEGIS Synthesizer (tools/)"]
    end

    subgraph Outside["Outside the Guarantee"]
        O1["Asymmetric Signatures (Ed25519 / Sigstore)"]
        O2["Honesty of External Telemetry Collectors"]
        O3["Dynamic Program Behavior Inside Component Code"]
    end

    Kernel --> Boundary --> Outside
```

Two automated guards enforce proof hygiene on every build (`scripts/verify.sh`):
- `scripts/check_forbidden.py`: comment- and string-aware lexical scanner banning `axiom`, `sorry`, `sorryAx`, `admit`, `native_decide`, and `ofReduceBool` across all 53 `.lean` files.
- `scripts/AxiomAudit.lean`: runs `#print axioms` on 132 key theorems and fails if *anything* outside Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) appears.

---

**Next:** See these foundations applied to security, concurrency, and evolution in [10-information-flow-protocols-and-evolution.md](10-information-flow-protocols-and-evolution.md), or jump to the full theorem index in [07-api-reference.md](07-api-reference.md).
