# The Kernel Axioms

The kernel is a finite relational theory of architecture descriptions. Its
constraints are the ten constructors of `KernelAxiom`, each a decidable
predicate on `Architecture` (`Architecture/Kernel/Syntax.lean`). There are no
Lean `axiom` declarations in the library: satisfaction is defined by `Holds`,
and executable checks are linked to that specification by reflection theorems.
Additional model layers are checked by validation and policy, not by new
kernel axioms.

## Carrier

`Architecture` is a record of finite lists over `Id = String`; every field has
a default (empty list, `none`, or `0`). Core fields:

| Group | Fields | Meaning |
|---|---|---|
| Components and interfaces | `components : List Id`, `componentOwners : List OwnerOf`, `ports : List Port`, `connectors : List Connector` | Runtime/deployment components, their owners, interface points, and interactions |
| Data | `stores : List DataStore`, `storeOwners : List OwnerOf`, `writes : List WriteAccess`, `reads : List ReadAccess` | Durable stores, store ownership, and direct access edges |
| Deployment | `deploymentUnits : List Id`, `placements : List Placement` | Deployment units and component placements |
| Goals and verification | `goals : List Goal`, `goalOwners : List OwnerOf`, `scenarios : List Scenario`, `fitnessFunctions : List FitnessFunction`, `assessments : List Assessment` | Goals, measurable scenarios, verification mechanisms, and recorded verdicts |
| Decisions | `decisions : List Decision`, `decisionOwners : List OwnerOf` | Architecture decisions and their owners |

`Port` carries `id`, `owner`, and `direction` (`provided` or `required`).
`Connector` joins a `client` port to a `server` port with `mode` (`sync` or
`async`). `Goal` has `id` and `priority` (`critical`, `important`, `optional`).
`FitnessFunction` has `id`, `scenario`, and `kind` (`test`, `monitor`, `review`,
`proof`, `analysis`). `Assessment` records `scenario`, `verdict` (`pass`,
`fail`, `unknown`), `source`, `artifactVersion`, `recordedAt`, and optional
`expiresAt` and `observed`.

Additional model layers are default-empty fields on `Architecture` (plus
`TradeStudy` fields for trade studies):

| Layer | Carrier fields | Main decidable checks |
|---|---|---|
| Governance and decisions | `principals`, `decisionRecords`, `decisionLinks`, `lifecycle`, `migrations`, `waivers` | `ownerPrincipalViolations`, `missingDecisionRecords`, `missingDecisionLinks`, `expiredWaivers`, `retiredComponentsInUse`, `deprecatedWithoutReplacement`, `incompleteMigrations`, `governancePolicyOk`; decision-link validation |
| Modules and layers | `modules`, `moduleDependencies`, `layers`, `moduleLayers` | `layerViolations`, `cyclicModules`, `modulePolicyOk` |
| Port contracts | `portContracts` | `contractsCompatible`, `missingContractConnectors`, `incompatibleContractConnectors`, `contractsOk` |
| Deployment | `environments`, `environmentUnits`, `failureDomains`, `unitDomains`, `replicaPolicies`, `separationRequirements` | `replicaDeficits`, `separationViolations`, `unitsMissingEnvironment`, `unitsMissingFailureDomain`, `deploymentPolicyOk` |
| Security | `trustZones`, `componentZones`, `dataClassifications`, `componentClearances`, `zoneGateways` | `dataAccessViolations`, `unauthorizedCrossZoneConnectors`, `securityPolicyOk` |
| Quantitative | `scenarioThresholds` | `thresholdMet`, `quantitativeIssues`, `quantitativeOk` |
| Provenance | `evidenceSources`, `modelVersion`, `asOf` (with the provenance fields of `Assessment`) | `assessmentProvenanceValid`, `invalidAssessments`, `scenarioAssessments` |
| Trade studies | `TradeStudy.goalWeights`, `weightedOptions`, `variants` (`OptionVariant`) | `Architecture/Semantics/Weighted.lean`, variant checks in validation, trade-study policy gate |

Runtime observations are supplied separately as `List RuntimeObservation`;
`Architecture/Semantics/Runtime.lean` holds `RuntimeIssue` and `runtimeIssues`
for reconciling them with the declared model. All additional `Architecture` fields default to empty or `0` (and optional
`Assessment` fields `expiresAt` and `observed` default to `none`), so core
records and independence witnesses remain values of `Architecture`. Structural problems in these layers, including duplicate and
dangling references across declared sorts, are reported as `ValidationProblem`s,
not as `KernelAxiom.uniqueIds` violations. Provenance validity is enforced by
the evidence filter and validation; `verificationGrounded` requires only that
fitness-function and assessment records reference declared scenarios.

## The ten axioms

`kernelAxioms` lists the ten constructors, `checkAxiom` interprets each one,
and `holds_iff_check` records that `Holds ax A ↔ checkAxiom ax A = true` is
definitional. `Holds ax A` is `checkAxiom ax A = true`, and
`WellFormed A` is `∀ ax ∈ kernelAxioms, Holds ax A`.

| `KernelAxiom` | Formulation | Rationale | Not claimed |
|---|---|---|---|
| `uniqueIds` | No duplicate within each of the nine sorts: components, ports, connectors, stores, deployment units, goals, scenarios, fitness functions, decisions | Identifiers must denote unambiguously | Cross-sort uniqueness, ID stability over time, or uniqueness in additional-layer sorts (checked by validation) |
| `componentOwner` | Every component has exactly one owner in `componentOwners`; every entry names a declared component | One accountable owner per component | That the owner is a declared `Principal` (policy checks `ownerPrincipalViolations`), competent, or available |
| `interfaceValidity` | Every port belongs to a declared component; every connector's `client` is a declared `required` port and its `server` is a declared `provided` port | Direction-correct, mediated interaction | Distinct endpoint components (self-connectors are permitted), contract compatibility, `CommMode` behavior, or absence of shared-data bypass |
| `dataSovereignty` | Each store has exactly one owner, a declared component; every store-ownership entry names a declared store; every write is by a declared component to a declared store it owns; every read names a declared component and store | Single ownership and single direct writer | That cross-owner reads are forbidden (reported only as advisory `crossOwnerRead`), runtime access control, physical isolation, or transactions |
| `deploymentTotal` | Every component has at least one placement in a declared deployment unit; every placement references declared components and units | Components are grounded in deployment | That every unit hosts a component, redundancy, availability, or failure-domain separation (checked by the deployment layer and policy) |
| `goalOwner` | Every goal has exactly one owner in `goalOwners`; every entry names a declared goal | Accountable goals | That the owner is a declared principal or that ownership is effective |
| `goalMeasurable` | Every goal has at least one scenario; every scenario names a declared goal | Goals are grounded in measurable scenarios | That the scenario metric validly or sufficiently operationalizes the goal, or any count beyond one |
| `verificationGrounded` | Every scenario has at least one fitness function; every fitness function names a declared scenario; every assessment names a declared scenario | No unverifiable scenarios or orphan verification records | That the fitness function is implemented or run, that a verdict is true, or that provenance and freshness hold (checked by `assessmentProvenanceValid` and validation) |
| `decisionOwner` | Every decision has exactly one owner in `decisionOwners`; every entry names a declared decision | Accountable architecture decisions | Rationale, alternatives, or links to affected elements (`DecisionRecord` and `DecisionLink` are checked by validation and policy); decisions need not exist |
| `substantive` | At least one component and at least one goal: `!A.components.isEmpty && !A.goals.isEmpty` | Non-vacuity of the description | Minimum counts beyond one, the existence of decisions, stakeholder coverage, or whether the goal is worthwhile |

## Non-vacuity and closed-world reading

Without `substantive`, the empty record would satisfy every universal axiom
vacuously, be vacuously `Aligned` because it has no goals, and pass `archOk`.
`substantive` rejects it: `Issue.axiomViolation .substantive` is reported in
`diagnosticIssues ({} : Architecture)` (`empty_reports_substantive`) and
`archOk ({} : Architecture) = false` (`emptyArchitecture_not_ok`). With the
other axioms, a well-formed description has at least one component owner, one
placement in a declared unit, one goal owner, one scenario, and one fitness
function; zero decisions remains permitted.

The kernel is closed-world over the submitted finite lists: every declared
entity and reference is checked, and nothing is quantified over unrepresented
elements. Identifiers are scoped by entity sort, so the same string may name a
component and a goal without ambiguity.

## Kernel reflection, validation, and policy

Kernel reflection is exact:

```lean
theorem kernelOk_eq_true_iff (A : Architecture) :
    kernelOk A = true ↔ WellFormed A

theorem mem_kernelViolations {A : Architecture} {ax : KernelAxiom} :
    ax ∈ kernelViolations A ↔ ax ∈ kernelAxioms ∧ ¬ Holds ax A

theorem kernelViolations_eq_nil_iff (A : Architecture) :
    kernelViolations A = [] ↔ WellFormed A
```

Validation adds structural and constraint checks on top of the kernel.
`architectureValidationProblems A` includes every kernel violation mapped to
`.kernelAxiom`, plus duplicate and dangling references and constraint problems
across the additional layers; invalid assessments appear as
`.invalidConstraint .invalidProvenance`. `architectureValid A` is true exactly
when this list is empty (`architectureValid_eq_true_iff`).

`CheckedArchitecture` is a proof-carrying wrapper produced by
`checkArchitecture A`:

```lean
theorem checkArchitecture_ok_iff (A : Architecture) :
    (∃ c : CheckedArchitecture, checkArchitecture A = .ok c) ↔
      architectureValid A = true

theorem checkArchitecture_ok_sound {A : Architecture} {c : CheckedArchitecture}
    (h : checkArchitecture A = .ok c) :
    c.value = A ∧ architectureValidationProblems A = []

theorem checkedArchitecture_kernelOk (c : CheckedArchitecture) :
    kernelOk c.value = true
```

Thus every accepted `CheckedArchitecture` satisfies all ten axioms. The
converse does not hold: `kernelOk A = true` does not imply
`architectureValid A = true`, because the additional layers can still contain
validation problems. Trade studies have the parallel path
`tradeStudyProblems`, `TradeStudyWellFormed`, `CheckedTradeStudy`, and
`checkTradeStudy`.

Policy profiles are configuration, not axioms. `PolicyProfile` is a finite
record of flags and minimum coverage counts, with presets `.minimal`,
`.standard`, and `.strict`. `policyViolations P A` evaluates the enabled
checks; `gateReport P A` exposes the validation, kernel, alignment, and policy
components and accepts exactly when validation and `archOk` pass and the
profile reports no violations (`gateReport_accepted_iff`). Each `PolicyProfile`
has `.minimal`, `.standard`, and `.strict` presets. In particular,
`PolicyProfile.strict` enables additional checks and still leaves `Holds` and
`WellFormed` unchanged; `verifiedArchitecture` and `variantStudy` in
`Architecture/Examples/Assurance.lean` satisfy the strict gate, while
`baseArchitecture` satisfies the minimal gate but not the standard gate. See
[JSON, CLI, and Policy Profiles](06-json-cli-policy.md) for profile
configuration, and [Consistency and Independence](02-consistency-and-independence.md),
[Soundness and Limits](03-soundness-and-limits.md), and
[Evidence and Trade-offs](04-evidence-and-tradeoffs.md) for the semantic layers.
