# 09 — Mathematical Foundations & Proof Architecture

This chapter is the mathematical reading of the Lean kernel: what the objects
are, what the ten axioms say as formulas, why the executable checks and the
declarative specifications coincide, and how three apparently different
analyses (module dependencies, information flow, synchronous-call deadlock)
are all proved complete by one graph-theoretic argument. It assumes
[01-axioms.md](01-axioms.md) for the informal statement of the axioms and
[03-soundness-and-limits.md](03-soundness-and-limits.md) for what is *not*
claimed; theorem names here are the exact names in `Architecture/Kernel/`,
`Architecture/Semantics/`, and `Architecture/Specs/`. The worked API for the
later chapters is collected in [07-api-reference.md](07-api-reference.md), and
the information-flow, protocol, refinement, and migration applications are in
[10-information-flow-protocols-and-evolution.md](10-information-flow-protocols-and-evolution.md).

Conventions. Lean names are in `monospace`. $A$ ranges over
`Architecture`, $ax$ over `KernelAxiom`, and lists are written as sets when the
order does not matter, with membership $x \in \ell$ meaning Lean's
`x ∈ ℓ` on the underlying `List`. $\top/\bot$ below are the Booleans
`true`/`false`, identified with propositions only through the reflection
lemmas of §2 — never by fiat.

## 1. The carrier: a finite multi-sorted structure

### 1.1 Sorts and relations

`Architecture/Kernel/Syntax.lean` defines one carrier type. There is a single
identifier sort,

```lean
abbrev Id := String
```

and each entity sort is a `List` of records whose fields are identifiers,
naturals, options, or small finite inductives (`PortDir`, `CommMode`
(`sync`/`async`), `Priority` (`critical`/`important`/`optional`),
`FitnessKind`, `Verdict`, `EvidenceSourceKind`, `PrincipalKind`,
`DecisionStatus`, `DecisionTargetKind`, `EnvironmentKind`,
`FailureDomainKind`, `SeparationKind`, `DataClassification`,
`Comparison` (`atLeast`/`atMost`/`equal`), `LifecycleState`,
`MigrationStatus`, `DeliveryGuarantee`). Mathematically, an architecture is
therefore a finite multi-sorted structure

$$
\mathfrak{A} \;=\; \bigl(\; S_1,\dots,S_k;\; R_1,\dots,R_m;\; f_1,\dots,f_n \;\bigr)
$$

whose sorts $S_i$ are finite lists of identifiers (or records destroyed by
their projections such as `Port.id`, `Goal.id`, `Scenario.id`), whose
relations $R_j$ are the list-valued fields (ownership, placement, dependency,
classification, …), and whose functions $f_j$ are the two scalars
`modelVersion, asOf : Nat`. Every field defaults (`:= []`, `:= none` outside
the carrier, `:= 0`), so the empty tuple is a legal value of the type; whether
it is a *model* is the job of `substantive` (§3.10).

`Id` is scoped by sort, not globally: the string `"orders"` may name a
component and a goal simultaneously. `uniqueIds` (§3.1) enforces uniqueness
*within* each of its nine sorts only.

### 1.2 The 47 fields, grouped

`structure Architecture` (`Kernel/Syntax.lean`) has exactly 47 fields.

**Core relational sorts (18).** Runtime structure and goals:

| field | type | reading |
|---|---|---|
| `components` | `List Id` | component sort $C$ |
| `componentOwners` | `List OwnerOf` | relation $Own_C \subseteq C \times Id$ (`subject`, `owner`) |
| `ports` | `List Port` | ports: `id`, `owner`, `direction : PortDir` |
| `connectors` | `List Connector` | joins: `id`, `client`, `server` (port ids), `mode : CommMode` |
| `stores` | `List DataStore` | store sort $St$ |
| `storeOwners` | `List OwnerOf` | relation $Own_{St} \subseteq St \times C$ |
| `writes` | `List WriteAccess` | relation $W \subseteq C \times St$ |
| `reads` | `List ReadAccess` | relation $R \subseteq C \times St$ |
| `deploymentUnits` | `List Id` | unit sort $U$ |
| `placements` | `List Placement` | relation $P \subseteq C \times U$ |
| `componentArtifacts` | `List ComponentArtifact` | expected `version`, optional `digest` per component |
| `goals` | `List Goal` | goal sort $G$, each with `priority` |
| `goalOwners` | `List OwnerOf` | relation $Own_G \subseteq G \times Id$ |
| `scenarios` | `List Scenario` | scenario sort $Sc$, each with `goal : Id` |
| `fitnessFunctions` | `List FitnessFunction` | each with `scenario`, `kind : FitnessKind` |
| `assessments` | `List Assessment` | evidence records (§5): `scenario`, `verdict`, `source`, `artifactVersion`, `recordedAt`, optional `expiresAt`, `observed`, `observedUnit`, `artifactDigest`, `commit`, `issuer`, `signature` |
| `decisions` | `List Decision` | decision sort $D$ |
| `decisionOwners` | `List OwnerOf` | relation $Own_D \subseteq D \times Id$ |

**Additional relational layers (19).** These default to empty and are not
inspected by the kernel axioms, but are the sorts the policy layers quantify
over: `principals` (`Principal`: `id`, `kind`), `modules` (`Module`),
`moduleDependencies` (`ModuleDependency`: `source`, `target`), `layers`
(`Layer`: `id`, `rank : Nat`), `moduleLayers` (`ModuleLayer`: `module_`,
`layer`), `portContracts` (`PortContract`: `port`, `name`, `major`, `minor`),
`environments` (`Environment`: `id`, `kind`), `environmentUnits`
(`EnvironmentUnit`: `unit`, `environment`), `failureDomains`
(`FailureDomain`: `id`, `kind`), `unitDomains` (`UnitDomain`: `unit`,
`domain`), `replicaPolicies` (`ComponentReplicaPolicy`: `component`,
`minReplicas`), `separationRequirements` (`SeparationRequirement`: `first`,
`second`, `kind`), `trustZones` (`TrustZone`: `id`, `trustLevel`),
`componentZones` (`ComponentZone`: `component`, `zone`), `dataClassifications`
(`StoreClassification`: `store`, `classification : DataClassification`),
`componentClearances` (`ComponentClearance`: `component`, `clearance`),
`zoneGateways` (`ZoneGateway`: `connector`, `approved`, optional `approver`,
`expiresAt`), `scenarioThresholds` (`ScenarioThreshold`: `scenario`, `unit`,
`op : Comparison`, `target : Nat`), `evidenceSources`
(`EvidenceSource`: `id`, `kind : EvidenceSourceKind`).

**Time scalars (2).** `modelVersion : Nat` (the version evidence must match,
§5) and `asOf : Nat` (the evaluation instant for freshness windows and
expiry checks).

**Evolution/governance layer (8).** `decisionRecords` (`DecisionRecord`:
`decision`, `status`, `rationale`), `decisionLinks` (`DecisionLink`:
`decision`, `target`, `targetKind`), `lifecycle` (`LifecycleRecord`:
`component`, `state`, `since`, optional `replacedBy`), `migrations`
(`Migration`: `id`, `fromComponent`, `toComponent`, `status`),
`waivers` (`Waiver`: `id`, `subject`, `owner`, `reason`, `expiresAt`,
optional `rule`), `declassifiers` (`Declassifier`: `connector`,
`maxSourceClassification`, `targetClassification`, `approver`, `expiresAt` —
see chapter 10), `connectorProtocols` (`ConnectorProtocol`: `connector`,
`delivery`, `idempotent`, `ordered`, optional `compensatingConnector`),
`attesters` (`Attester`: `id`, `publicKey`, `algorithm`).

$18 + 19 + 2 + 8 = 47$. ✓

### 1.3 Closed-world semantics

The structure is read under a **closed-world assumption**: the denotation of a
sort is exactly its list. There is no implicit completion, no nullable
reference, and no "unknown" element. Formally, for a sort list $\ell$ and a
reference $r : Id$,

$$
\llbracket r \rrbracket_{\ell} \;=\; \begin{cases} r & r \in \ell \\ \text{invalid} & r \notin \ell.\end{cases}
$$

Every kernel axiom below is a conjunction of (i) *totality* clauses ("for
every $x \in \ell$, …") and (ii) *referential* clauses ("for every record,
its fields lie in the declared lists"). An undeclared identifier is never
silently invented a denotation; it makes the referring clause false. This is
what makes all checks decidable by list scans (`List.all`, `List.any`,
`List.contains`, `List.find?`) and what makes the graph-completeness argument
of §4 possible: the vertex set is a concrete finite list whose length bounds
every simple path. The price of closed-world reading is discussed in
[03-soundness-and-limits.md](03-soundness-and-limits.md): absence of a record
means absence of the fact, not ignorance about it.

## 2. Boolean reflection: `Bool ↔ Prop`, `Holds`, `FirstWhere`

### 2.1 Two presentations of every predicate

Every predicate in the library exists twice.

* **Executable** (`Bool`): a function computed by structural recursion over
  lists — `noDuplicates`, `exactlyOneOwner`, `checkAxiom`, `kernelOk`,
  `assessmentProvenanceValid`, `dominates`, `expandFlow`, `refines`, …
  These run in the CLI and are evaluated on closed terms by `decide`.
* **Declarative** (`Prop`): a first-order statement with explicit quantifiers
  over list membership — `Holds`, `WellFormed` (`Kernel/Axioms.lean`), and
  the `*Spec` definitions in `Architecture/Specs/*.lean`
  (`EvidenceSourceDeclaredSpec`, `Dominates`, `NonInterferenceSpec`,
  `RefinesSpec`, `SafeMigrationStepSpec`, …).

**Boolean reflection** is the proved theorem schema

$$
\mathrm{check}\;A = \top \;\longleftrightarrow\; \mathrm{Spec}\;A
\qquad\text{(\texttt{*_eq_true_iff})}
$$

connecting the two. The kernel instance is in `Kernel/Axioms.lean`:

```lean
def Holds (ax : KernelAxiom) (A : Architecture) : Prop :=
  checkAxiom ax A = true

def WellFormed (A : Architecture) : Prop :=
  ∀ ax ∈ kernelAxioms, Holds ax A

def kernelOk (A : Architecture) : Bool :=
  kernelAxioms.all (fun ax => checkAxiom ax A)

theorem holds_iff_check (ax : KernelAxiom) (A : Architecture) :
    Holds ax A ↔ checkAxiom ax A = true := Iff.rfl

theorem kernelOk_eq_true_iff (A : Architecture) :
    kernelOk A = true ↔ WellFormed A
```

`holds_iff_check` is `Iff.rfl` because `Holds` is *defined* as the equation;
`kernelOk_eq_true_iff` does the real work of distributing `= true` over
`List.all` (`List.all_eq_true`). Around it sit
`mem_kernelViolations : ax ∈ kernelViolations A ↔ ax ∈ kernelAxioms ∧ ¬ Holds ax A`,
`kernelViolations_eq_nil_iff`, `wellFormed_iff_kernelViolations_eq_nil`, and
`wellFormed_holds`. The same pattern recurs in every `Specs/` file, e.g.
`evidenceSourceDeclared_eq_true_iff`, `assessmentProvenanceValid_eq_true_iff`
(`Specs/Evidence.lean`), `dominates_eq_true_iff` (§6),
`mem_reachableWithin_iff` (§4), `ifcPolicyOk_eq_true_iff_nonInterference`
(chapter 10), `safeMigrationStep_eq_true_iff` (chapter 10).

### 2.2 `FirstWhere` / `FirstMatch`: specifying `find?`

Reflection needs one delicate ingredient: most lookups are *first-match*
(`List.find?`), and "first" is a property of the list order, not of the set of
elements. `Architecture/Specs/Common.lean` specifies it declaratively:

```lean
def FirstWhere {α : Type} (p : α → Prop) (l : List α) (a : α) : Prop :=
  p a ∧ ∃ pre post, l = pre ++ a :: post ∧ ∀ x ∈ pre, ¬ p x

def FirstMatch {α : Type} (p : α → Prop) (l : List α) : Option α → Prop
  | some a => FirstWhere p l a
  | none => ∀ x ∈ l, ¬ p x
```

i.e. $a$ is the first element satisfying $p$ iff $p(a)$ and every element
before $a$ in $\ell$ fails $p$; `none` iff no element satisfies $p$. The
reflection lemmas are

* `find?_eq_some_iff_firstWhere : l.find? p = some a ↔ FirstWhere (fun x => p x = true) l a`
* `find?_eq_none_iff_firstMatch : l.find? p = none ↔ FirstMatch (fun x => p x = true) l none`
* `firstWhere_unique : FirstWhere p l a → FirstWhere p l b → a = b` (first
  match is unique — proved by reducing to `find?` with `decide (p x)`),
* `firstWhere_head`, `firstWhere_tail`, `firstWhere_mem`, and
  `beq_eq_true_iff_eq : (a == b) = true ↔ a = b`.

`FirstMatch`/`FirstWhere` are the specifications behind every `*For` /
`*Of` lookup spec, e.g. `ClearanceForSpec` in `Specs/Security.lean`:
`clearanceFor A c = some h ↔ ∃ x, FirstWhere (fun y => y.component = c) A.componentClearances x ∧ x.clearance = h`.
Duplicate entries in a lookup list therefore have a *specified* meaning —
the first one wins — rather than an implementation accident. (For the
duplicate-free helper lemmas used in §4, `Common.lean` also proves
`ListSpec.nodup_eraseDups` and `ListSpec.nodup_length_eq_of_mem_iff`.)

### 2.3 Why reflection separates decision procedures from specifications

Three consequences deserve emphasis.

1. **The executable layer stays computational.** Checks are plain `Bool`
   functions over `List.all/any/find?/filterMap`; they compile to the CLI
   checker and reduce by `decide` on closed examples (`baseArchitecture_wellFormed`,
   every `broken*` countermodel in §3.12, the worked examples in chapter 10).
   No proof term is needed to *run* a check.
2. **The specification layer stays honest.** A `*Spec` is a `Prop` with
   `∀`/`∃` over membership — the statement a human reviewer can audit against
   the intended mathematics. The `Bool` code is never trusted by definition;
   it is *proved* equal to the spec (`*_eq_true_iff`). A bug in a scan
   (wrong quantifier, wrong direction) is a failed proof, not a wrong
   verdict.
3. **The two failure modes are distinguishable.** If `checkAxiom ax A = false`
   for a concrete $A$, reflection turns it into $\neg\mathrm{Holds}\;ax\;A$
   propositionally; if a *specification* has no model, that is a theorem
   about the `Prop`, independent of any implementation. §3.11–3.12 exploit
   exactly this separation: consistency and independence are statements
   about `Holds`/`WellFormed`, proved by exhibiting `Architecture` values.

## 3. The ten kernel axioms

`Kernel/Axioms.lean` declares

```lean
inductive KernelAxiom where
  | uniqueIds | componentOwner | interfaceValidity | dataSovereignty
  | deploymentTotal | goalOwner | goalMeasurable | verificationGrounded
  | decisionOwner | substantive
```

with `kernelAxioms` the full list in that order and `KernelAxiom.label`
giving them kebab-case names (`"unique-identifiers"`, `"component-ownership"`,
`"interface-validity"`, `"data-sovereignty"`, `"deployment-totality"`,
`"goal-ownership"`, `"goal-measurability"`, `"verification-grounding"`,
`"decision-ownership"`, `"substantive-description"`). `checkAxiom` dispatches
to one `Bool` function per axiom (table below), and
`Holds ax A := checkAxiom ax A = true`. Shared helpers:
`noDuplicates xs := xs.all (fun x => xs.count x == 1)`,
`ownerCount entries s := (entries.filter (fun e => e.subject == s)).length`,
`exactlyOneOwner entries s := ownerCount entries s == 1`,
`findOwner entries s := (entries.find? (fun e => e.subject == s)).map (·.owner)`.

For each axiom we give the mathematical content, then its Lean form. Write
$C = A.\mathrm{components}$, $Own_C = A.\mathrm{componentOwners}$, etc., and
$\mathrm{cnt}(\ell, x)$ for the multiplicity of $x$ in $\ell$.

### 3.1 `uniqueIds` — identifiers are unique within each sort

$$
\forall \ell \in \{C,\; \mathrm{ids}(\mathrm{ports}),\; \mathrm{ids}(\mathrm{connectors}),\;
\mathrm{ids}(\mathrm{stores}),\; U,\; \mathrm{ids}(\mathrm{goals}),\;
\mathrm{ids}(\mathrm{scenarios}),\; \mathrm{ids}(\mathrm{fitnessFunctions}),\;
\mathrm{ids}(\mathrm{decisions})\},\quad \forall x,\ \mathrm{cnt}(\ell,x) = 1 \lor x \notin \ell .
$$

```lean
def uniqueIds (A : Architecture) : Bool :=
  noDuplicates A.components &&
  noDuplicates (A.ports.map Port.id) && … && noDuplicates (A.decisions.map Decision.id)
```

Nine sorts. Uniqueness is *intra*-sort only (§1.1) and does not cover the
optional layers (modules, zones, …); duplicates there are validation/policy
concerns, not kernel violations.

### 3.2 `componentOwner` — every component has exactly one owner

$$
\bigl(\forall c \in C,\ \mathrm{cnt}(\mathrm{subj}(Own_C), c) = 1\bigr)
\;\wedge\;
\bigl(\forall e \in Own_C,\ e.\mathrm{subject} \in C\bigr).
$$

```lean
def componentOwner (A : Architecture) : Bool :=
  A.components.all (fun c => exactlyOneOwner A.componentOwners c) &&
  A.componentOwners.all (fun e => A.components.contains e.subject)
```

The *owner value* need not be a declared `Principal` at kernel level; that
strengthening is governance policy (see [07-api-reference.md](07-api-reference.md)).

### 3.3 `interfaceValidity` — ports belong to components; connectors are well-typed

$$
\bigl(\forall p \in \mathrm{ports},\ p.\mathrm{owner} \in C\bigr)
\;\wedge\;
\bigl(\forall k \in \mathrm{connectors},\
(\exists p \in \mathrm{ports}, p.\mathrm{id} = k.\mathrm{client} \wedge p.\mathrm{direction} = \mathtt{required})
\;\wedge\;
(\exists p \in \mathrm{ports}, p.\mathrm{id} = k.\mathrm{server} \wedge p.\mathrm{direction} = \mathtt{provided})\bigr).
$$

```lean
def interfaceValidity (A : Architecture) : Bool :=
  A.ports.all (fun p => A.components.contains p.owner) &&
  A.connectors.all (fun k =>
    A.ports.any (fun p => p.id == k.client && p.direction == .required) &&
    A.ports.any (fun p => p.id == k.server && p.direction == .provided))
```

Endpoint components need not be distinct: **self-connectors are permitted**
by design (a component may call itself); rejecting them is a policy choice.

### 3.4 `dataSovereignty` — single owner, single writer, valid reads

The strongest axiom. Let $\mathrm{owner}(s) = $ `findOwner A.storeOwners s`.

$$
\begin{aligned}
& \bigl(\forall s \in St,\ \mathrm{cnt}(\mathrm{subj}(Own_{St}), s) = 1 \wedge \mathrm{owner}(s) \in C\bigr)
\;\wedge\;
\bigl(\forall e \in Own_{St},\ e.\mathrm{subject} \in St\bigr) \\
&{}\wedge
\bigl(\forall (w \to s) \in W,\ w \in C \wedge s \in St \wedge \mathrm{owner}(s) = w\bigr)
\;\wedge\;
\bigl(\forall (r \to s) \in R,\ r \in C \wedge s \in St\bigr).
\end{aligned}
$$

```lean
def dataSovereignty (A : Architecture) : Bool :=
  A.stores.all (fun s =>
    exactlyOneOwner A.storeOwners s.id &&
    match findOwner A.storeOwners s.id with
    | some o => A.components.contains o
    | none => false) &&
  A.storeOwners.all (fun e => A.stores.any (fun s => s.id == e.subject)) &&
  A.writes.all (fun w =>
    A.components.contains w.writer &&
    A.stores.any (fun s => s.id == w.store) &&
    match findOwner A.storeOwners w.store with
    | some o => o == w.writer
    | none => false) &&
  A.reads.all (fun r =>
    A.components.contains r.reader &&
    A.stores.any (fun s => s.id == r.store))
```

Note the asymmetry the formula makes visible: **writes** must come from the
owner, **reads** need only be referentially valid. Cross-owner reads are not
kernel violations; they are advisory diagnostics (`Issue.crossOwnerRead`,
§5.4) that strict policy may promote to errors. Chapter 10 generalizes this
from direct writes to transitive flows.

### 3.5 `deploymentTotal` — every component is placed in a declared unit

$$
\bigl(\forall c \in C,\ \exists p \in P,\ p.\mathrm{component} = c \wedge p.\mathrm{unit} \in U\bigr)
\;\wedge\;
\bigl(\forall p \in P,\ p.\mathrm{component} \in C \wedge p.\mathrm{unit} \in U\bigr).
$$

```lean
def deploymentTotal (A : Architecture) : Bool :=
  A.components.all (fun c =>
    A.placements.any (fun p => p.component == c && A.deploymentUnits.contains p.unit)) &&
  A.placements.all (fun p =>
    A.components.contains p.component && A.deploymentUnits.contains p.unit)
```

"At least one placement" — redundancy, replica counts, and failure-domain
separation live in the deployment layer, not the kernel.

### 3.6 `goalOwner` — every goal has exactly one owner

Same shape as §3.2 with $Own_G$ over $G$:

$$
\bigl(\forall g \in G,\ \mathrm{cnt}(\mathrm{subj}(Own_G), g.\mathrm{id}) = 1\bigr)
\wedge
\bigl(\forall e \in Own_G,\ e.\mathrm{subject} \in \mathrm{ids}(G)\bigr).
$$

### 3.7 `goalMeasurable` — every goal has a scenario; every scenario has a goal

$$
\bigl(\forall g \in G,\ \exists s \in Sc,\ s.\mathrm{goal} = g.\mathrm{id}\bigr)
\;\wedge\;
\bigl(\forall s \in Sc,\ \exists g \in G,\ g.\mathrm{id} = s.\mathrm{goal}\bigr).
$$

```lean
def goalMeasurable (A : Architecture) : Bool :=
  A.goals.all (fun g => A.scenarios.any (fun s => s.goal == g.id)) &&
  A.scenarios.all (fun s => A.goals.any (fun g => g.id == s.goal))
```

### 3.8 `verificationGrounded` — every scenario has a fitness function; records name declared scenarios

$$
\begin{aligned}
& \bigl(\forall s \in Sc,\ \exists f \in FF,\ f.\mathrm{scenario} = s.\mathrm{id}\bigr)
\wedge
\bigl(\forall f \in FF,\ \exists s \in Sc,\ s.\mathrm{id} = f.\mathrm{scenario}\bigr) \\
{}\wedge{} &
\bigl(\forall a \in \mathrm{assessments},\ \exists s \in Sc,\ s.\mathrm{id} = a.\mathrm{scenario}\bigr).
\end{aligned}
$$

```lean
def verificationGrounded (A : Architecture) : Bool :=
  A.scenarios.all (fun s => A.fitnessFunctions.any (fun f => f.scenario == s.id)) &&
  A.fitnessFunctions.all (fun f => A.scenarios.any (fun s => s.id == f.scenario)) &&
  A.assessments.all (fun a => A.scenarios.any (fun s => s.id == a.scenario))
```

This axiom grounds the *chain* $G \to Sc \to FF$ and assessment references;
whether a fitness function is implemented or an assessment is trustworthy is
§5's provenance question. Note the `assessments` clause: verification
*records* must name declared scenarios, even records that §5 will later
discard as unprovenanced.

### 3.9 `decisionOwner` — every decision has exactly one owner

Same shape as §3.2/§3.6 with $Own_D$ over $D$. Crucially,
$D = \varnothing$ satisfies it vacuously: decisions are allowed to be absent,
but never ownerless.

### 3.10 `substantive` — non-vacuity

$$
C \neq \varnothing \;\wedge\; G \neq \varnothing,
\qquad\text{Lean:}\quad
\mathtt{def\ substantive\ (A)} :=\ !A.components.isEmpty\ \&\&\ !A.goals.isEmpty .
$$

Every other axiom is universal/conditional and is satisfied vacuously by the
empty architecture $\{\}$ (all lists empty, scalars $0$). `substantive` is
the sole axiom that forces content — and, downstream, it forces the existence
of at least one component owner, placement, goal owner, scenario, and fitness
function (via §3.2, §3.5–§3.8, whose antecedent sorts are now nonempty), but
*not* of any decision. It is the difference between "no counterexample found
because nothing was asserted" and an actual model; see `emptyArchitecture`
in §3.12.

### 3.11 Consistency: `kernel_consistent`

Consistency means the axiom set has a model **in the object language**:
$\exists A,\ \mathrm{WellFormed}\;A$. `Kernel/Witness.lean` constructs one,
`baseArchitecture`: components `["web", "orders"]`, owners `team-web` /
`team-orders`, ports `web.orders.req` (`required`, owner `web`) and
`orders.api.prov` (`provided`, owner `orders`), one `sync` connector
`web-to-orders`, store `orders.db` owned by and written/read by `orders`,
one unit `prod-cluster` hosting both, goal `checkout-correctness`
(`critical`, owner `team-orders`), scenario `checkout-latency`, one fitness
function `ff-checkout-latency` (`.test`), one passing assessment from
`ci-checkout` (`artifactVersion 1 = modelVersion`, `recordedAt 50 ≤ asOf 100`,
`expiresAt 200`), decision `d-sync-checkout` owned by `team-orders`, with
`principals` `team-web/team-orders/team-compliance` and
`evidenceSources [⟨"ci-checkout", .test⟩]`.

```lean
theorem baseArchitecture_wellFormed : WellFormed baseArchitecture := by
  rw [← kernelOk_eq_true_iff]
  decide

theorem baseArchitecture_no_violations : kernelViolations baseArchitecture = [] := by
  decide

theorem kernel_consistent : ∃ A : Architecture, WellFormed A :=
  ⟨baseArchitecture, baseArchitecture_wellFormed⟩

theorem kernel_consistent_no_violations :
    ∃ A : Architecture, WellFormed A ∧ kernelViolations A = [] :=
  ⟨baseArchitecture, baseArchitecture_wellFormed, baseArchitecture_no_violations⟩
```

The proof is `decide`: `kernelOk baseArchitecture` is a closed `Bool` term,
and Lean's kernel reduces it. This is ordinary kernel computation over
`Decidable` instances — emphatically not `native_decide`, which would add the
axiom `ofReduceBool` to the trusted base and is forbidden (§7). Consistency
here is constructive: a named term, not a non-existence-of-proof argument.

### 3.12 Independence: `kernel_independent`

For a single axiom, independence from the rest is

```lean
def Independent (ax : KernelAxiom) : Prop :=
  ∃ A : Architecture,
    (∀ b ∈ kernelAxioms, b ≠ ax → Holds b A) ∧ ¬ Holds ax A
```

— a **countermodel**: a model of the other nine that falsifies $ax$. The
executable mirror is

```lean
def checkAllExcept (ax : KernelAxiom) (A : Architecture) : Bool :=
  (kernelAxioms.filter (fun b => b != ax)).all (fun b => checkAxiom b A)

def isIndependenceWitness (ax : KernelAxiom) (A : Architecture) : Bool :=
  checkAllExcept ax A && !checkAxiom ax A
```

with the reflection lemma `isIndependenceWitness_iff` and the constructor
`independent_of_witness : isIndependenceWitness ax A = true → Independent ax`.
Each countermodel is a one-field perturbation of `baseArchitecture`
(`{ baseArchitecture with … }`), and each independence theorem is
`independent_of_witness (by decide)`:

| theorem | witness | the single break |
|---|---|---|
| `independent_uniqueIds` | `brokenUniqueIds` | append duplicate port `web.orders.req` |
| `independent_componentOwner` | `brokenComponentOwner` | drop `web`'s owner entry (keep only `orders`) |
| `independent_interfaceValidity` | `brokenInterfaceValidity` | connector server endpoint = `web.orders.req` (a `required` port) |
| `independent_dataSovereignty` | `brokenDataSovereignty` | add write `⟨"web", "orders.db"⟩` (non-owner write) |
| `independent_deploymentTotal` | `brokenDeploymentTotal` | placements only `[⟨"web", "prod-cluster"⟩]`; `orders` unplaced |
| `independent_goalOwner` | `brokenGoalOwner` | `goalOwners := []` |
| `independent_goalMeasurable` | `brokenGoalMeasurable` | add owned goal `audit-trail` with no scenario |
| `independent_verificationGrounded` | `brokenVerificationGrounded` | `fitnessFunctions := []` |
| `independent_decisionOwner` | `brokenDecisionOwner` | add decision `d-new` with no owner |
| `independent_substantive` | `emptyArchitecture` (`:= {}`) | satisfies the other nine vacuously; `components = goals = []` |

```lean
theorem kernel_independent :
    ∀ ax ∈ kernelAxioms, Independent ax
```

proved by case-split on `ax ∈ kernelAxioms` (ten-way `rcases`), and

```lean
theorem removing_any_axiom_enlarges_models (ax : KernelAxiom) (hax : ax ∈ kernelAxioms) :
    ∃ A : Architecture,
      (∀ b ∈ kernelAxioms, b ≠ ax → Holds b A) ∧ ¬ Holds ax A :=
  kernel_independent ax hax
```

### 3.13 What independence does and does not mean

**Does mean.** For each $ax$, the conjunction of the other nine does not
semantically entail $ax$ over the class of finite `Architecture` structures:
$\bigwedge_{b \neq ax} \mathrm{Holds}\;b \;\not\models\; \mathrm{Holds}\;ax$.
Equivalently (`removing_any_axiom_enlarges_models`), deleting any one axiom
strictly enlarges the model class — there is a structure admitted by the
remaining nine and rejected by the tenth. No axiom is redundant *given the
carrier and the other nine*, so `kernelOk` cannot be simplified by dropping
a check.

**Does not mean.**

* It is not syntactic independence `⊬` in some external proof system, nor a
  statement about the Lean axioms (`propext` etc., §7). The countermodels
  are terms of the object language, checked by `decide`.
* It does not say the axioms are *true of the world*, mutually unrelated as
  concepts (several share the `exactlyOneOwner` pattern by design), or
  minimal in an absolute sense — each countermodel depends on the shared
  carrier (`baseArchitecture`) and on the other axioms holding.
* It does not say each axiom is *necessary for a good architecture*; it says
  each carries information not carried by the others. Whether that
  information is the *right* information is the subject of
  [03-soundness-and-limits.md](03-soundness-and-limits.md).

## 4. Graph-theoretic completeness: walk shortening and the pigeonhole bound

Three analyses in the library are, at bottom, reachability questions on a
finite directed graph whose vertices are a declared list:

* **modules** (`Specs/Modules.lean`): is there a dependency cycle? edges from
  `moduleDependencies`;
* **information flow** (`Specs/InformationFlow.lean`): can a classified
  store's data reach a lower-clearance component? edges from connectors
  (chapter 10, §1);
* **protocols** (`Specs/Protocols.lean`): is there a synchronous-call cycle?
  edges from `sync` connectors (chapter 10, §2).

Each executable check searches only to a **bounded depth** ($|V| + 1$ BFS
expansions from a one-step frontier). This section proves the shared
mathematical fact that makes the bound complete: *every walk over declared
vertices can be shortened to a simple (nodup) walk, whose length is at most
$|V|$ by pigeonhole*. The three files instantiate the same five-step template
with different edge relations; we give it once (§§4.1–4.3, using the Modules
names) and tabulate the instances (§4.4).

### 4.1 Bounded reachability vs explicit walks

Two inductive presentations of "$v$ is reachable from $u$ in $k$ steps":

```lean
inductive ReachesIn (A : Architecture) : Nat → Id → Id → Prop
  | zero {u : Id} : ReachesIn A 0 u u
  | succ {k : Nat} {u v w : Id} :
      ModuleEdge A u v → ReachesIn A k v w → ReachesIn A (k+1) u w

inductive Walk (A : Architecture) : Id → List Id → Id → Prop
  | here (u : Id) : Walk A u [] u
  | step {u v w : Id} {rest : List Id} :
      ModuleEdge A u v → Walk A v rest w → Walk A u (v :: rest) w
```

where `ModuleEdge A u v := ∃ d ∈ A.moduleDependencies, d.source = u ∧ d.target = v`.
`ReachesIn` counts steps; `Walk` *records* the intermediate vertices
(`nodes`, excluding the start $u$, including the final $v$ when nonempty).
They are equivalent by length:

* `Walk.toReachesIn : Walk A u nodes v → ReachesIn A nodes.length u v`
* `ReachesIn.toWalk : ReachesIn A k u v → ∃ nodes, nodes.length = k ∧ Walk A u nodes v`
* `Walk.append`, `Walk.split_at : Walk A u (pre ++ x :: post) w → (∃ _ : Walk A u (pre ++ [x]) x, Walk A x post w)`

and the executable BFS is characterized against `ReachesIn` by

```lean
theorem mem_reachableWithin_iff (A : Architecture) (n : Nat) (frontier : List Id) (x : Id) :
    x ∈ reachableWithin A n frontier ↔
      ∃ f ∈ frontier, ∃ k, k ≤ n ∧ ReachesIn A k f x
```

(`reachableWithin` is the recursive frontier expansion
`frontier.eraseDups ++ reachableWithin A n (expandModules A frontier)`, with
`mem_expandModules_iff : v ∈ expandModules A frontier ↔ ∃ u ∈ frontier, ModuleEdge A u v`.)
The cycle check is then

```lean
def hasDependencyCycleFrom (A : Architecture) (m : Id) : Bool :=
  let successors := expandModules A [m]
  (reachableWithin A (A.modules.length + 1) successors).contains m
```

— start from the *one-step successors* of $m$ (forcing length $\ge 1$), expand
$|V|+1$ times, and ask whether $m$ is reached again. Its unconditional
reflection is

```lean
theorem hasDependencyCycleFrom_eq_true_iff (A : Architecture) (m : Id) :
    hasDependencyCycleFrom A m = true ↔ HasDependencyCycleFromSpec A m
-- HasDependencyCycleFromSpec A m := ∃ k, 1 ≤ k ∧ k ≤ A.modules.length + 2 ∧ ReachesIn A k m m
```

(the $+2$ counts the peeled first step plus the $+1$ horizon). This direction
needs no hypotheses: bounded search found a cycle $\Rightarrow$ a cycle exists.

### 4.2 Shortening: deleting cycles from a walk

The converse — a cycle of *any* length is found by the bounded search —
rests on cycle deletion. Suppose `Walk A u nodes v` with `¬ nodes.Nodup`:
some intermediate vertex $x$ occurs twice, i.e.
`nodes = … x :: … x :: …`. Split the tail at the second occurrence
(`Walk.split_at`) and splice: the prefix up to the first $x$, followed by the
suffix after the second $x$, is again a walk $u \to v$, strictly shorter, and
still nonempty if the original was. Formally
(`Specs/Modules.lean`, and identically `FlowWalk.exists_shorter_of_not_nodup`,
`SyncWalk.exists_shorter_of_not_nodup`):

```lean
theorem Walk.exists_shorter_of_not_nodup {A : Architecture} :
    ∀ {u v : Id} {nodes : List Id}, Walk A u nodes v → ¬ nodes.Nodup →
      ∃ nodes', Walk A u nodes' v ∧ nodes' ≠ [] ∧ nodes'.length < nodes.length
```

Iterating deletion terminates because length is a natural number strictly
decreasing (`Nat.strongRecOn` on the length):

```lean
theorem Walk.exists_nodup_of_nonempty (A : Architecture) :
    ∀ (n : Nat) (u v : Id) (nodes : List Id), nodes.length = n →
      Walk A u nodes v → nodes ≠ [] →
      ∃ nodes', Walk A u nodes' v ∧ nodes'.Nodup ∧ nodes' ≠ [] ∧
        nodes'.length ≤ nodes.length
```

Every nonempty walk therefore has a **simple** (nodup) walk between the same
endpoints, no longer than it. This is the constructive finite-graph fact that
a shortest walk never repeats a vertex — proved here by explicit splicing
rather than by minimality arguments, so it is usable computationally.

### 4.3 Pigeonhole: a nodup walk over declared vertices has length ≤ |V|

If every intermediate vertex lies in the declared list $L$ (e.g.
`A.modules.map Module.id`, or `A.components`), then a nodup walk's vertex list
is a duplicate-free sublist of a finite set of size $|L|$, so its length is at
most $|L|$. The library proves the needed list lemma without assuming
`L` itself is nodup:

```lean
theorem nodup_length_le_of_forall_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs L : List α} (hnod : xs.Nodup)
    (hsub : ∀ x, x ∈ xs → x ∈ L) : xs.length ≤ L.length
```

(`Specs/Modules.lean`; it erases duplicates of $L$, filters to members of
`xs`, and uses `ListSpec.nodup_length_eq_of_mem_iff` from
`Specs/Common.lean` — two nodup lists with the same members have the same
length — plus `length_eraseDups_le`). Declaredness of walk vertices is
propagated edge-by-edge by e.g.
`Walk.nodes_mem_of_declared : (∀ d ∈ A.moduleDependencies, d.source ∈ A.modules.map Module.id ∧ d.target ∈ A.modules.map Module.id) → Walk A u nodes v → u ∈ A.modules.map Module.id → ∀ x ∈ nodes, x ∈ A.modules.map Module.id`
(and the analogues `FlowWalk.nodes_mem_of_declared`,
`SyncWalk.nodes_mem_of_declared`).

**The bound.** Combining §§4.2–4.3: any walk $u \leadsto v$ through declared
vertices yields a simple walk of length $\le |V|$ (the $+1$ in the executable
horizons $|V|+1$ is slack absorbing the peeled first step / zero-step case;
the cycle specs state the resulting bound as $|V|+2$ total steps). Hence
bounded BFS to depth $|V|+1$ is *complete*: if any walk exists, a walk within
the horizon exists. This is the finite pigeonhole principle — a nodup list of
length $>|V|$ over an $|V|$-element vertex set would repeat an element —
used as a length bound rather than as a cardinality contradiction.

### 4.4 The three instances and their unbounded-completeness theorems

| | Modules (`Specs/Modules.lean`) | Information flow (`Specs/InformationFlow.lean`) | Protocols (`Specs/Protocols.lean`) |
|---|---|---|---|
| edge (`Prop`) | `ModuleEdge A u v` | `FlowEdgeSpec A srcRank u v` | `SyncCallEdge A u v` |
| steps (`Prop`) | `ReachesIn A k u v` | `FlowReachesIn A srcRank k u v` | `SyncReachesIn A k u v` |
| walk (`Prop`) | `Walk A u nodes v` | `FlowWalk A srcRank u nodes v` | `SyncWalk A u nodes v` |
| executable (`Bool`) | `reachableWithin`, `expandModules` | `flowReachableWithin`, `expandFlow` | `syncReachableWithin`, `expandSync` |
| check | `hasDependencyCycleFrom A m` | `transitiveFlowViolationsForStore` (depth `A.components.length + 1`) | `hasSyncCycleFrom A c` |
| bounded spec | `HasDependencyCycleFromSpec` ($k \le |\mathrm{modules}|+2$) | `mem_flowReachableWithin_iff`, `mem_transitiveFlowViolations_iff` | `HasSyncCycleFromSpec` ($k \le |\mathrm{components}|+2$) |
| shortening | `Walk.exists_shorter_of_not_nodup`, `Walk.exists_nodup_of_nonempty` | `FlowWalk.exists_shorter_of_not_nodup`, `FlowWalk.exists_nodup_of_nonempty` | `SyncWalk.exists_shorter_of_not_nodup`, `SyncWalk.exists_nodup_of_nonempty` |
| declared hypothesis | `ModuleDependenciesDeclared A` ($+$ `m ∈ A.modules.map Module.id`) | `FlowEndpointsDeclared A` | `SyncEdgesDeclared A` ($+$ `c ∈ A.components`) |
| unbounded theorem | `hasDependencyCycleFrom_iff_cycle : hasDependencyCycleFrom A m = true ↔ HasDependencyCycleSpec A m` | `FlowReachesIn.exists_bounded_of_declared : FlowReachesIn A srcRank k u v → ∃ k' ≤ A.components.length + 1, FlowReachesIn A srcRank k' u v`; consumed by `ifcPolicyOk_eq_true_iff_nonInterference` | `hasSyncCycleFrom_iff_cycle : hasSyncCycleFrom A c = true ↔ HasSyncCycleSpec A c` |

where `HasDependencyCycleSpec A m := ∃ k, 1 ≤ k ∧ ReachesIn A k m m` and
`HasSyncCycleSpec A c := ∃ k, 1 ≤ k ∧ SyncReachesIn A k c c` quantify over
*all* lengths. In each `*_iff_cycle` proof the bounded-to-unbounded direction
is definitional (drop the upper bound), and the unbounded-to-bounded
direction is exactly §§4.2–4.3: `ReachesIn.toWalk` → nonempty (from $k \ge 1$)
→ `exists_nodup_of_nonempty` → `nodes_mem_of_declared` → `nodup_length_le_of_forall_mem`
→ `Walk.toReachesIn` with length $\le |V|+2$. Policy-level corollaries:
`modulePolicyOk_eq_true_iff_of_declared`,
`mem_cyclicModules_iff_cycle`, and (chapter 10)
`ifcPolicyOk_eq_true_iff_nonInterference`,
`mem_syncDeadlockComponents_iff_cycle`, `protocolsOk_eq_true_iff_of_declared`.

**Why the declared-endpoints hypothesis is load-bearing.** Without it, a walk
may pass through undeclared vertices, and a nodup walk need not fit in $|V|$:
the pigeonhole step fails, and indeed the bounded check could miss a long walk
through phantom vertices. Note the asymmetry: bounded $\Rightarrow$ unbounded
(the `*_eq_true_iff` theorems) is hypothesis-free, because a found bounded walk
*is* a walk; only completeness (unbounded $\Rightarrow$ bounded) needs
declaredness. A secondary subtlety: the hypotheses are stated endpoint-wise
(`∀ d ∈ A.moduleDependencies, d.source ∈ … ∧ d.target ∈ …`;
`FlowEndpointsDeclared` additionally requires every `reads` reader to be
declared; `SyncEdgesDeclared` quantifies over resolved connector endpoints),
so they are themselves checkable list properties of $A$.

## 5. Evidence logic and quantitative thresholds

### 5.1 Provenance filtering

`Semantics/Evidence.lean` never trusts a raw assessment. An assessment $a$
is **grounded** iff three independent conditions hold:

```lean
def evidenceSourceDeclared (A : Architecture) (source : Id) : Bool :=
  A.evidenceSources.any (fun s => s.id == source)

def assessmentFresh (A : Architecture) (a : Assessment) : Bool :=
  a.recordedAt <= A.asOf &&
    match a.expiresAt with
    | none => true
    | some expiry => A.asOf <= expiry

def assessmentProvenanceValid (A : Architecture) (a : Assessment) : Bool :=
  evidenceSourceDeclared A a.source &&
  a.artifactVersion == A.modelVersion &&
  assessmentFresh A a
```

i.e. $\mathrm{Valid}(A,a) \iff \mathrm{Declared}(a.\mathrm{source}) \wedge
a.\mathrm{artifactVersion} = A.\mathrm{modelVersion} \wedge
a.\mathrm{recordedAt} \le A.\mathrm{asOf} \wedge
(a.\mathrm{expiresAt} = \mathtt{none} \vee A.\mathrm{asOf} \le \mathrm{expiry})$.
Only grounded assessments enter scenario semantics:

```lean
def invalidAssessments (A : Architecture) : List Assessment :=
  A.assessments.filter (fun a => !assessmentProvenanceValid A a)

def scenarioAssessments (A : Architecture) (sid : Id) : List Assessment :=
  A.assessments.filter (fun a => a.scenario == sid && assessmentProvenanceValid A a)
```

with `mem_invalidAssessments_iff`. Stale (i.e. `recordedAt > asOf` or
`asOf > expiresAt`), wrong-version, or
undeclared-source assessments are *ignored*, not treated as failures — the
`invalidAssessments` list is the audit trail of what was discarded. The
specifications and reflections are in `Specs/Evidence.lean`:
`EvidenceSourceDeclaredSpec`, `AssessmentFreshSpec`,
`AssessmentProvenanceSpec`, and `evidenceSourceDeclared_eq_true_iff`,
`assessmentFresh_eq_true_iff`, `assessmentProvenanceValid_eq_true_iff`.

### 5.2 Three-valued scenario and goal semantics

Over grounded assessments for scenario $sid$:

```lean
def hasPass (A) (sid) : Bool := (scenarioAssessments A sid).any (fun a => a.verdict == .pass)
def hasFail (A) (sid) : Bool := (scenarioAssessments A sid).any (fun a => a.verdict == .fail)
def evidenceConflict (A) (sid) : Bool := hasPass A sid && hasFail A sid
def scenarioSatisfied (A) (sid) : Bool := hasPass A sid && !hasFail A sid
def scenarioUnverified (A) (sid) : Bool := !hasPass A sid && !hasFail A sid
```

Truth table (over the two grounded Booleans):

| `hasPass` | `hasFail` | `scenarioSatisfied` | `scenarioUnverified` | `evidenceConflict` |
|---|---|---|---|---|
| `true` | `true` | — | — | ✓ |
| `true` | `false` | ✓ | — | — |
| `false` | `true` | — | — | — |
| `false` | `false` | — | ✓ | — |

(`scenarioSatisfied_iff`, `scenarioUnverified_iff`, `evidenceConflict_iff`.)
A scenario is satisfied only on *positive* evidence with no negative
evidence; absence of evidence is a third state, **unverified**, distinct from
both pass and fail. A contradictory scenario (`hasPass ∧ hasFail`) is
neither satisfied nor unverified — it is a conflict, reported separately.

Goals aggregate their scenarios (`scenariosForGoal A gid :=
A.scenarios.filter (·.goal == gid)`):

```lean
def goalHasFailure (A) (gid) : Bool := (scenariosForGoal A gid).any (fun s => hasFail A s.id)
def goalHasAllPass (A) (gid) : Bool :=
  let ss := scenariosForGoal A gid
  !ss.isEmpty && ss.all (fun s => scenarioSatisfied A s.id)

inductive GoalStatus where | satisfied | unverified | violated

def goalStatus (A) (gid) : GoalStatus :=
  if goalHasFailure A gid then .violated
  else if goalHasAllPass A gid then .satisfied
  else .unverified
```

$$
\mathrm{status}(gid) = \begin{cases}
\mathtt{violated} & \exists s \in \mathrm{scen}(gid),\ \mathrm{hasFail}(s)\\
\mathtt{satisfied} & \mathrm{scen}(gid) \neq \varnothing \wedge \forall s,\ \mathrm{Sat}(s)\\
\mathtt{unverified} & \text{otherwise (no failure, but not all-pass).}
\end{cases}
$$

The nonemptiness guard in `goalHasAllPass` matters: a goal with *no* scenarios
is unverified, not vacuously satisfied (for a `WellFormed` $A$,
`goalMeasurable` makes this unreachable, but `goalStatus` is total on all
`Architecture` values). Propositional wrappers: `ScenarioSatisfied`,
`EvidenceConflict`, `GoalViolated`, `GoalSatisfied`, `GoalUnverified`,
`GoalMisaligned` ($:= \neg\mathrm{GoalSatisfied}$), with reflections
`goalStatus_satisfied_iff`, `goalStatus_violated_iff`,
`goalStatus_unverified_iff`, `goalMisaligned_eq_true_iff`; lists
`misalignedGoals / violatedGoals / unverifiedGoals` with
`mem_misalignedGoals`, `mem_violatedGoals`, `mem_unverifiedGoals`.

$$
\mathrm{Aligned}(A) := \forall g \in A.\mathrm{goals},\ \mathrm{GoalSatisfied}\;A\;g.\mathrm{id},
\qquad
\mathrm{PrebuildReady}(A) := \mathrm{WellFormed}(A) \wedge
(\forall g, \neg\mathrm{GoalViolated}) \wedge (\forall s, \neg\mathrm{EvidenceConflict}).
$$

`allGoalsSatisfied_iff :
allGoalsSatisfied A = true ↔ Aligned A`. Note `PrebuildReady` tolerates
*unverified* goals (no failure yet) while `Aligned` does not — readiness to
build vs demonstrated alignment are different predicates, deliberately.

### 5.3 Quantitative thresholds (syntax)

The carrier records, per scenario, a threshold
`ScenarioThreshold { scenario, unit, op : Comparison, target : Nat }` with
`Comparison ∈ {atLeast, atMost, equal}` (e.g. "latency ≤ 200 ms" as
`⟨"checkout-latency", "ms", .atMost, 200⟩`, cf. the passing assessment in
`baseArchitecture` with `observed 120`, `observedUnit "ms"`). Assessments
carry the measured side as optional `observed : Option Nat` /
`observedUnit : Option Id`. The quantitative layer
(`Semantics/Quantitative.lean`, see [07-api-reference.md](07-api-reference.md))
evaluates such thresholds against grounded observations; at the kernel level
the point to retain is the same three-valued discipline: a missing measured
value or a unit mismatch is an *issue*, not a silent pass.

### 5.4 Diagnostics: soundness and completeness

`Semantics/Diagnostics.lean` packages kernel, evidence, and goal verdicts
into one auditable list. `Issue` has five constructors —
`axiomViolation (ax)`, `evidenceConflict (scenario)`, `goalViolated (goal)`,
`goalUnverified (goal)`, `crossOwnerRead (reader, store, owner)` — and

```lean
def diagnosticIssues (A : Architecture) : List Issue :=
  (kernelViolations A).map Issue.axiomViolation ++
  ((evidenceConflicts A).map Issue.evidenceConflict ++
    ((violatedGoals A).map Issue.goalViolated ++
      ((unverifiedGoals A).map Issue.goalUnverified ++
        crossOwnerReads A)))

def archOk (A : Architecture) : Bool :=
  kernelOk A && allGoalsSatisfied A
```

`crossOwnerReads` reports reads whose reader is not the store's recorded
owner (`findOwner A.storeOwners r.store ≠ r.reader`); it is **advisory** and
deliberately excluded from `archOk`. The declarative meaning is
`IssueHolds A : Issue → Prop` (e.g. `IssueHolds A (.axiomViolation ax) :=
ax ∈ kernelAxioms ∧ ¬ Holds ax A`), with per-constructor membership lemmas
`mem_axiomViolation_issue_iff`, `mem_evidenceConflict_issue_iff`,
`mem_goalViolated_issue_iff`, `mem_goalUnverified_issue_iff`,
`mem_crossOwnerRead_iff`. The headline results:

* **Soundness.** `diagnosticIssues_sound : i ∈ diagnosticIssues A → IssueHolds A i`.
  Nothing reported is spurious: every listed issue really holds, propositionally.
* **Completeness (kernel).** `kernelViolation_reported : ax ∈ kernelAxioms → ¬ Holds ax A → Issue.axiomViolation ax ∈ diagnosticIssues A`.
* **Completeness (evidence).** `evidenceConflict_reported : ScenarioDeclared A sid → EvidenceConflict A sid → Issue.evidenceConflict sid ∈ diagnosticIssues A`.
* **Completeness (goals).** `misalignedGoal_reported : g ∈ A.goals → ¬ GoalSatisfied A g.id → Issue.goalViolated g.id ∈ diagnosticIssues A ∨ Issue.goalUnverified g.id ∈ diagnosticIssues A`.
* **Verdict reflection.** `archOk_eq_true_iff : archOk A = true ↔ WellFormed A ∧ Aligned A`
  (via `kernelOk_eq_true_iff` and `allGoalsSatisfied_iff`).
* **Clean-audit characterization.** `clean_implies_wellFormed_and_aligned :
  diagnosticIssues A = [] → WellFormed A ∧ Aligned A` and conversely
  `wellFormed_and_aligned_implies_archOk`. Note the one-way subtlety:
  `WellFormed ∧ Aligned` gives `archOk = true` but `diagnosticIssues A` may
  still contain advisory `crossOwnerRead` warnings, so `archOk` is strictly
  weaker than a clean audit. Finally `prebuildReady_of_compact :
  kernelOk A = true → violatedGoals A = [] → evidenceConflicts A = [] → PrebuildReady A`.

Together, soundness + the three completeness lemmas say `diagnosticIssues`
is an *exact* executable presentation of `IssueHolds`: reported $\iff$ holds,
for every constructor.

## 6. Order theory of trade studies

`Semantics/Tradeoffs.lean` studies a finite set of design options against
the goals of a fixed architecture. Everything is **relative to the explored
option set** — `Achievable` and friends quantify over `S.options`, never over
all conceivable architectures.

```lean
structure DesignOption where
  id : Id
  satisfies : List Id   -- goal ids this option claims to satisfy

structure TradeStudy where
  architecture : Architecture
  options : List DesignOption := []
  chosen : Option Id := none
  goalWeights : List GoalWeight := []
  weightedOptions : List WeightedOption := []
  variants : List OptionVariant := []
```

`optionSatisfies o gid := o.satisfies.contains gid` (propositional:
`SatisfiesGoal o gid := gid ∈ o.satisfies`); the chosen option is *resolved*
by `chosenOption S` (via `optionById`, a `find?`), and unresolved choice
behaves conservatively: `chosenFullyAligned` etc. are `false`, and
`chosenDominatedBy`/`weightedChosenDominatedBy` are `[]`. Alignment tiers use
priority filters `criticalGoals A` (`priority == .critical`) and
`requiredGoals A` (`priority != .optional`, i.e. critical + important):
`optionFullyAligned / optionRequiredAligned / optionCriticalAligned` are
`goalsSatisfied … o`, with reflections `optionFullyAligned_eq_true_iff` etc.
and chosen forms `chosenFullyAligned_iff`,
`chosenFullyAligned_iff_exists` (and Required/Critical analogues). Sacrificed
goals: `sacrificedGoals S o` with `mem_sacrificedGoals_iff` /
`SacrificedBy`, `SacrificedByChosen`.

### 6.1 Achievability, compatibility, forced trade-offs

```lean
def achievable (S : TradeStudy) (gid : Id) : Bool :=
  S.options.any (fun o => optionSatisfies o gid)

def compatible (S : TradeStudy) (gid hid : Id) : Bool :=
  S.options.any (fun o => optionSatisfies o gid && optionSatisfies o hid)

def infeasibleGoal (S : TradeStudy) (gid : Id) : Bool := !achievable S gid

def forcedTradeoff (S : TradeStudy) (gid hid : Id) : Bool :=
  achievable S gid && achievable S hid && !compatible S gid hid
```

Propositionally (`Achievable`, `Compatible`, `Infeasible`, `ForcedTradeoff`):
$\mathrm{Ach}(g) := \exists o \in \mathrm{options},\ g \in o.\mathrm{satisfies}$;
$\mathrm{Compat}(g,h) := \exists o,\ g \wedge h \in o.\mathrm{satisfies}$;
$\mathrm{Forced}(g,h) := \mathrm{Ach}(g) \wedge \mathrm{Ach}(h) \wedge \neg\mathrm{Compat}(g,h)$.
Reflections: `achievable_eq_true_iff`, `compatible_eq_true_iff`,
`infeasibleGoal_eq_true_iff`, `forcedTradeoff_eq_true_iff`. Read
$\mathrm{Forced}(g,h)$ carefully: it is a theorem *about the explored set* —
both goals are individually attainable, jointly they are not (among explored
options), so any choice sacrifices one. It does not assert joint
unattainability in principle; an unexplored option could refute it. The
`TradeStudy` doc-comment in the source says exactly this: "Every notion below
is relative to the explored option set."

### 6.2 Strict Pareto dominance: `Dominates`

For declared goals $G = S.\mathrm{architecture}.\mathrm{goals}$:

$$
\mathrm{Dominates}(S, b, w) := \underbrace{\bigl(\forall g \in G,\ g \in w.\mathrm{satisfies} \Rightarrow g \in b.\mathrm{satisfies}\bigr)}_{\text{weak: } b \text{ keeps everything } w \text{ has}}
\;\wedge\;
\underbrace{\bigl(\exists g \in G,\ g \in b.\mathrm{satisfies} \wedge g \notin w.\mathrm{satisfies}\bigr)}_{\text{strict: } b \text{ gains something}} .
$$

```lean
def Dominates (S : TradeStudy) (better worse : DesignOption) : Prop :=
  (∀ g ∈ S.architecture.goals, g.id ∈ worse.satisfies → g.id ∈ better.satisfies) ∧
  (∃ g ∈ S.architecture.goals, g.id ∈ better.satisfies ∧ g.id ∉ worse.satisfies)

def dominates (S : TradeStudy) (better worse : DesignOption) : Bool :=
  S.architecture.goals.all
    (fun g => !optionSatisfies worse g.id || optionSatisfies better g.id) &&
  S.architecture.goals.any
    (fun g => optionSatisfies better g.id && !optionSatisfies worse g.id)
```

with `dominates_eq_true_iff`. This is strict Pareto dominance restricted to
declared goals: entries in `satisfies` naming undeclared goals are ignored
(the quantifier is over `S.architecture.goals`, not over `o.satisfies`), and
the strictness clause makes it irreflexive — no option dominates itself, and
two options satisfying exactly the same declared goals do not dominate each
other. `chosenDominatedBy S` lists explored options dominating the resolved
chosen one (`mem_chosenDominatedBy_iff` / `ChosenDominatedBy`). Order-theoretically,
$\mathrm{Dominates}$ is the strict part of the product order on
$\{0,1\}^G$ pulled back along $o \mapsto o.\mathrm{satisfies} \cap G$:
reflexive closure is $\sqsupseteq$, and the strictness witness picks out
$\sqsupset$.

### 6.3 Interval utility and conservative robust dominance

`Semantics/Weighted.lean` refines §6.2 with uncertainty. Each goal $g$ has a
weight (`GoalWeight {goal, weight}`; `goalWeightFor S gid` returns the first
match's weight, **0 if missing**). Each option $o$ has interval scores
(`PartialScore {goal, low, high}`, grouped in `WeightedOption {optionId,
scores}`; retrieved by `weightedOptionFor`, `partialScoreFor`, both
first-match `find?`). Utility of option $o$ is the interval

$$
U(o) \;=\; \bigl[\,L(o),\, U(o)\,\bigr], \qquad
L(o) = \sum_{g \in G} \mathrm{low}(o,g)\cdot w(g), \qquad
U(o) = \sum_{g \in G} \mathrm{high}(o,g)\cdot w(g),
$$

exactly as defined (missing score or missing weight contributes 0 — the
convention is total, so no option is left without bounds; the examples
`missingWeightStudy` / `missingScoreStudy` pin `missing_weight_contributes_zero`,
`missing_score_contributes_zero`):

```lean
def utilityLower (S : TradeStudy) (optionId : Id) : Nat :=
  (S.architecture.goals.map (fun g =>
    match partialScoreFor S optionId g.id with
    | none => 0
    | some score => score.low * goalWeightFor S g.id)).sum

def utilityUpper (S : TradeStudy) (optionId : Id) : Nat := … -- score.high …
```

**Robust dominance** is interval dominance with the uncertainty resolved
*against* the claimant:

```lean
def robustlyDominates (S : TradeStudy) (better worse : Id) : Bool :=
  (better != worse) &&
  (utilityLower S better >= utilityUpper S worse) &&
  (utilityUpper S better > utilityUpper S worse)
```

$$
b \succ_R w \;:\Longleftrightarrow\; b \neq w \;\wedge\; L(b) \ge U(w) \;\wedge\; U(b) > U(w).
$$

Even $b$'s worst case reaches $w$'s best case, and $b$'s best case strictly
exceeds $w$'s — so under *every* resolution of the intervals, $b$ is at least
as good as $w$, and possibly strictly better. The strictness on the upper
bound excludes degenerate cases: identical intervals do not dominate
(`identicalStudy`, `identical_intervals_not_dominating`), and merely tying on
the upper bound fails even if the lower bound clears
(`upperTieStudy`: `wide = [0,10]`, `point = [10,10]`, weight 1 —
`robustlyDominates "point" "wide" = false` because $U(\mathrm{point}) =
U(\mathrm{wide})$, pinned by `upper_tie_not_dominating`).

Worked example `weightedStudy` (single base goal, weight 2): $a = [0,0]$,
$b = [10,20]$, $c = [14,16]$ (`utility_a/b/c`). Then
`b_robustly_dominates_a` and `c_robustly_dominates_a` hold, but neither
$b \succ_R c$ ($L(b)=10 < U(c)=16$) nor $c \succ_R b$ ($L(c)=14 < U(b)=20$):
overlapping intervals are incomparable robustly, however attractive their
midpoints. `weightedChosenDominatedBy weightedStudy = ["b", "c"]`
(`chosen_a_dominated_by_b_and_c`, chosen $= a$), and
`weightedFrontier weightedStudy = ["b", "c"]` (`weighted_frontier_b_and_c`),
where `weightedFrontier` keeps options not robustly dominated by any explored
option, in declaration order. Unresolved choice yields no dominators
(`unresolvedChosenStudy`, `unresolved_chosen_empty`, `no_chosen_empty`).

The relationship to §6.2 is deliberate separation, not subsumption:
`Dominates` is qualitative Pareto dominance over crisp `satisfies` sets;
`robustlyDominates` is quantitative conservative dominance over interval
utilities. An option can Pareto-dominate another while its interval is too
wide to robustly dominate it, and vice versa the interval test never looks at
which goals are satisfied. `checkTradeStudy` / `tradeStudyWellFormed`
(validation layer, [07-api-reference.md](07-api-reference.md)) reject studies
with duplicate option ids etc. before either order is given gate semantics —
raw inputs to the pure functions above are accepted as-is, exactly as
`TradeStudy`'s doc-comment warns.

## 7. Trusted computing base and axiom discipline

### 7.1 What is trusted

When Lean accepts a theorem, the trusted base is small and specific:

1. **The Lean 4 kernel** — the term checker that re-elaborates every proof
   term (including terms produced by tactics and by `decide` on closed
   `Bool`/`Decidable` goals). Every `by decide` in this library
   (`baseArchitecture_wellFormed`, the ten `independent_*` theorems, the
   worked examples in chapter 10) is checked by kernel reduction: the kernel
   itself evaluates `kernelOk baseArchitecture` to `true`. If the kernel
   accepts the term, the proposition follows from the definitions, regardless
   of what any tactic promised.
2. **`{propext, Classical.choice, Quot.sound}`** — Lean's three standard
   axioms, the only ones `#print axioms` ever reports for this project's
   theorems (§7.2). `propext` (propositional extensionality), `Classical.choice`
   (choice / decidability of arbitrary propositions, used e.g. in
   `firstWhere_unique`'s `classical` step and in list-lemma proofs), and
   `Quot.sound` (soundness of quotient types) are part of Lean's own logical
   foundation, shared by the entire ecosystem. They are *permitted* because
   removing them would make ordinary mathematics unprovable, not because this
   project needs them as assumptions about architectures: no kernel axiom
   (§3) is a Lean `axiom`; `KernelAxiom` is an inductive type of *names*.

Everything else is untrusted and must earn its way in: tactics produce proof
terms the kernel rechecks; the CLI's `Bool` functions are proved equal to
their specifications (§2); JSON parsing is outside the trusted base (parsed
values are rechecked by the same `Bool` predicates before any verdict is
issued — see [06-json-cli-policy.md](06-json-cli-policy.md) /
[07-api-reference.md](07-api-reference.md)).

### 7.2 Enforcement: `AxiomAudit.lean` and `check_forbidden.py`

Two independent guards, both run by `scripts/verify.sh`, enforce the
discipline mechanically.

**(a) Axiom audit.** `scripts/AxiomAudit.lean` contains a long list of
`#print axioms <theorem>` commands — for these chapters: `kernel_consistent`,
`kernel_consistent_no_violations`, `kernel_independent`,
`independent_substantive`, `removing_any_axiom_enlarges_models`,
`diagnosticIssues_sound`, `kernelViolation_reported`,
`evidenceConflict_reported`, `misalignedGoal_reported`,
`clean_implies_wellFormed_and_aligned`, `archOk_eq_true_iff`,
`chosenCriticalAligned_iff_exists`, `forcedTradeoff_eq_true_iff`,
`dominates_eq_true_iff`, `ifcPolicyOk_eq_true_iff_nonInterference`,
`hasSyncCycleFrom_iff_cycle`, `protocolsOk_eq_true_iff_of_declared`,
`refines_eq_true_iff`, `safeMigrationStep_eq_true_iff`, and many more
(`refines_preserves_write_sovereignty` and `safeMigrationPlan_all_wellFormed`
in chapter 10 are proved from these audited reflections). Running
`lake env lean scripts/AxiomAudit.lean` prints, per declaration, either
"No axioms" or `depends on axioms: [propext, Classical.choice, Quot.sound]`
(subsets thereof). `verify.sh` then parses that output and **fails the build**
if any reported axiom lies outside the allowed set
`{propext, Classical.choice, Quot.sound}`. This catches what a source scan
cannot: a secretly introduced axiom hiding behind an innocent-looking
constant, or `native_decide`'s `ofReduceBool` leaking into a proof.

**(b) Forbidden-token scan.** `scripts/check_forbidden.py` scans every
project `*.lean` file (comment- and string-aware: it strips nested block
comments, line comments, quoted identifiers, character/raw/string literals,
and scans interpolation holes `{…}` inside `s!"…"` as code) for the
whole-word tokens

```
axiom, sorry, sorryAx, admit, native_decide, ofReduceBool
```

and fails on any hit; it also runs a `--self-test` with embedded traps
(a `sorry` inside a comment is fine, one inside `s!"{by sorry}"` is not;
`my_sorry_free_identifier` is fine because matching is word-boundary).
`verify.sh` additionally fails if the build output contains
`declaration uses 'sorry'`. A note on scope, for accuracy: the scanner's
token list is exactly the six above — it does not itself token-ban the Lean
keywords `partial`/`unsafe`; the project simply contains no `partial` or
`unsafe` definitions, and any future circumvention through them would still
have to pass (a): `#print axioms` plus kernel rechecking of every proof term,
which is where such escapes are caught. (See also `scripts/check_extension.py`,
run by `verify.sh`, for the extension-surface invariants.)

The effect: a green `scripts/verify.sh` run is checkable evidence that (i) no
proof shortcut token appears anywhere in the sources, (ii) the build emits no
`sorry` warning, and (iii) every audited theorem depends only on Lean's
standard axioms or none. The TCB is thereby reduced to the Lean kernel, its
three standard axioms, the two guard scripts, and the human-audited
specifications of §2 — the `Bool` implementations and the CLI are evidence,
not trust.

## 8. Summary

| layer | executable (`Bool`) | specification (`Prop`) | reflection |
|---|---|---|---|
| kernel | `kernelOk`, `kernelViolations` | `Holds`, `WellFormed` | `kernelOk_eq_true_iff`, `holds_iff_check` |
| lookup | `List.find?` | `FirstWhere`, `FirstMatch` | `find?_eq_some_iff_firstWhere`, `find?_eq_none_iff_firstMatch` |
| evidence | `assessmentProvenanceValid`, `goalStatus` | `AssessmentProvenanceSpec`, `GoalSatisfied`… | `assessmentProvenanceValid_eq_true_iff`, `goalStatus_*_iff` |
| diagnostics | `diagnosticIssues`, `archOk` | `IssueHolds`, `Aligned` | `diagnosticIssues_sound`, `*_reported`, `archOk_eq_true_iff` |
| trade-offs | `achievable`, `dominates`, `robustlyDominates` | `Achievable`, `Dominates` | `achievable_eq_true_iff`, `dominates_eq_true_iff` |
| graphs | `reachableWithin` (+ flow/sync variants) | `ReachesIn`/`Walk` (+ variants) | `mem_reachableWithin_iff`, `*_iff_cycle`, `FlowReachesIn.exists_bounded_of_declared` |

The pattern to carry into chapter 10: *specify propositionally, implement by
finite search, prove them equal, and — for reachability over a declared
finite vertex set — prove the search horizon complete by walk shortening plus
pigeonhole.* Chapter 10 applies this to information flow, behavioral
protocols, refinement homomorphisms, and safe evolution: see
[10-information-flow-protocols-and-evolution.md](10-information-flow-protocols-and-evolution.md).
For the cryptography, code-generation, and conformance layers built on the
same discipline, see
[11-cryptography-codegen-and-conformance.md](11-cryptography-codegen-and-conformance.md);
for end-to-end use, [12-synthesizer-and-architecture-walkthrough.md](12-synthesizer-and-architecture-walkthrough.md).
