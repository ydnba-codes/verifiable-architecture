# Soundness and Limits

This document states which executable checks are proved to match their
declarative specifications, which additional-layer checks are decidable but
not fully reflected, and what remains outside the formal fragment. All results
concern the finite carrier and predicates described in
[The Kernel Axioms](01-axioms.md); the trust boundary is explicit.

## Proved guarantees

### Kernel reflection

`Holds ax A` is definitionally `checkAxiom ax A = true`, and `WellFormed A` is
`∀ ax ∈ kernelAxioms, Holds ax A`. The executable checker is exact:

```lean
theorem kernelOk_eq_true_iff (A : Architecture) : kernelOk A = true ↔ WellFormed A
theorem mem_kernelViolations {A : Architecture} {ax : KernelAxiom} :
    ax ∈ kernelViolations A ↔ ax ∈ kernelAxioms ∧ ¬ Holds ax A
theorem kernelViolations_eq_nil_iff (A : Architecture) :
    kernelViolations A = [] ↔ WellFormed A
```

Thus `kernelViolations A` has no false positives or false negatives for the
ten kernel predicates, `wellFormed_holds` extracts any axiom from
`WellFormed`, and `kernelViolation_reported` ensures each violation appears in
`diagnosticIssues`.

### Evidence provenance and diagnostics

`Evidence.lean` admits only provenance-valid assessments into evidence
semantics. `assessmentProvenanceValid A a` holds when `a.source` is declared in
`A.evidenceSources` (`evidenceSourceDeclared`), `a.artifactVersion =
A.modelVersion`, and `assessmentFresh A a` holds (`a.recordedAt <= A.asOf`, and
when `a.expiresAt = some e`, `A.asOf <= e`). Filtering is exact:

```lean
theorem mem_invalidAssessments_iff {A : Architecture} {a : Assessment} :
    a ∈ invalidAssessments A ↔ a ∈ A.assessments ∧ assessmentProvenanceValid A a = false
```

`scenarioAssessments A sid` filters assessments by scenario and provenance, so
all scenario verdicts, conflicts, and goal statuses use only valid records.
Validation reports each invalid assessment as
`.invalidConstraint .invalidProvenance a.scenario`.

Diagnostics satisfy both directions of their specifications:

- `diagnosticIssues_sound`: if `i ∈ diagnosticIssues A`, then `IssueHolds A i`;
- completeness: `kernelViolation_reported`, `evidenceConflict_reported`,
  `misalignedGoal_reported`, and `mem_crossOwnerRead_iff`;
- verdict reflection: `archOk_eq_true_iff` proves `archOk A = true ↔
  WellFormed A ∧ Aligned A`; `clean_implies_wellFormed_and_aligned` and
  `wellFormed_and_aligned_implies_archOk` connect empty issue lists to
  well-formedness and alignment; `prebuildReady_of_compact` proves a compact
  sufficient condition for `PrebuildReady`.

`diagnosticIssues A = []` also excludes advisory `crossOwnerRead` warnings,
whereas `archOk` deliberately ignores them. `Aligned A` is
`∀ g ∈ A.goals, GoalSatisfied A g.id`.

### Trade-study membership and alignment

Basic predicates reflect their declarative definitions:

```lean
theorem achievable_eq_true_iff (S : TradeStudy) (gid : Id) : achievable S gid = true ↔ Achievable S gid
theorem compatible_eq_true_iff (S : TradeStudy) (gid hid : Id) : compatible S gid hid = true ↔ Compatible S gid hid
theorem forcedTradeoff_eq_true_iff (S : TradeStudy) (gid hid : Id) : forcedTradeoff S gid hid = true ↔ ForcedTradeoff S gid hid
theorem dominates_eq_true_iff (S : TradeStudy) (better worse : DesignOption) : dominates S better worse = true ↔ Dominates S better worse
```

The same holds for `infeasibleGoal_eq_true_iff`,
`goalsSatisfied_eq_true_iff`, `optionFullyAligned_eq_true_iff`,
`optionRequiredAligned_eq_true_iff`, `optionCriticalAligned_eq_true_iff`, and
`chosenFullyAligned_iff_exists`, `chosenRequiredAligned_iff_exists`,
`chosenCriticalAligned_iff_exists`. Report membership is exhaustive over
declared goals and options: `mem_forcedTradeoffPairs_iff` characterizes
`forcedTradeoffPairs` as pairs of declared goal IDs with `ForcedTradeoff`;
`mem_criticalConflictPairs_iff` characterizes `criticalConflictPairs` as pairs
of declared critical goal IDs with `ForcedTradeoff`; and
`mem_chosenDominatedBy_iff`, `mem_sacrificedGoals_iff`, and
`mem_sacrificedByChosen_iff` give the declarative meaning of each reported
member. Raw `chosenDominatedBy` does not filter by option ID, so duplicate
option IDs cannot hide a same-ID dominator (`duplicateOption_dominator_not_hidden`);
validation rejects duplicates via `TradeStudyProblem.duplicateOption`
(`duplicateOption_reported`, `duplicateOption_not_well_formed`), and strict
dominance is irreflexive.

### Validation and gate entry points

| Theorem | Statement |
|---|---|
| `architectureValid_eq_true_iff` | `architectureValid A = true ↔ architectureValidationProblems A = []` |
| `checkArchitecture_ok_iff` | `(∃ c : CheckedArchitecture, checkArchitecture A = .ok c) ↔ architectureValid A = true` |
| `checkArchitecture_ok_sound` | `checkArchitecture A = .ok c → c.value = A ∧ architectureValidationProblems A = []` |
| `checkedArchitecture_kernelOk` | `kernelOk c.value = true` |
| `tradeStudyWellFormed_eq_true_iff` | `tradeStudyWellFormed S = true ↔ tradeStudyProblems S = []` |
| `checkTradeStudy_ok_iff` | `(∃ c : CheckedTradeStudy, checkTradeStudy S = .ok c) ↔ TradeStudyWellFormed S` |
| `checkTradeStudy_ok_sound` | `checkTradeStudy S = .ok c → c.value = S ∧ tradeStudyProblems S = []` |
| `gateReport_accepted_iff` | `(gateReport P A).accepted = true ↔ architectureValid A = true ∧ archOk A = true ∧ policyViolations P A = []` |
| `tradeStudyGateReport_accepted_iff` | `(tradeStudyGateReport P S).accepted = true ↔ tradeStudyProblems S = [] ∧ tradeStudyPolicyProblems P S = []` |

`CheckedArchitecture` and `CheckedTradeStudy` are proof-carrying wrappers:
successful checking records that the problem list is empty, and
`checkedArchitecture_kernelOk` derives kernel well-formedness from validation.
`architectureValidationProblems` covers kernel violations, duplicate and
dangling references across additional layers, invalid provenance, decision
targets, self-separation, self-migration, and other constraint codes;
`tradeStudyProblems` adds duplicate options, unknown or duplicate satisfied
goals, unresolved chosen options, goal-weight and weighted-score problems,
invalid intervals, and variant consistency (`variantMismatches`,
`derivedSatisfiedGoals`). The gate theorems relate acceptance to these
executable problem lists; they do not supply an independent declarative
specification for every `ValidationProblem` or `PolicyViolation` constructor.

### Bounded-completeness contract

For every finite `Architecture` and `TradeStudy` representable by these types,
kernel axiom satisfaction, evidence status over provenance-valid assessments,
goal alignment, forced trade-offs, critical conflicts, Pareto dominance,
chosen-option dominance and sacrifice membership, validation entry points, and
policy gate acceptance are decided by executable Boolean functions, with the
corresponding `iff` or soundness/completeness theorem proved in Lean. The
decision is relative to the declared finite model, the recorded evidence, and
the supplied options and policy profile.

## Reflection boundary for additional layers

Validation and gate entry-point theorems are proved, but not every predicate in
the additional model layers has a full `iff` reflection theorem or a general
soundness/completeness proof. `Modules.lean`, `Contracts.lean`,
`Deployment.lean`, `Security.lean`, `Quantitative.lean`, `Governance.lean`,
`Weighted.lean`, and `Runtime.lean` provide decidable checks backed by
machine-checked `decide` examples:

- module layer direction (`layerViolations`) and cycle membership
  (`cyclicModules`), port contract compatibility (`contractsCompatible`,
  `contractsOk`), replica and separation checks (`replicaDeficits`,
  `separationViolations`, `deploymentPolicyOk`), security checks
  (`dataAccessViolations`, `unauthorizedCrossZoneConnectors`,
  `securityPolicyOk`), threshold checks (`quantitativeIssues`,
  `quantitativeOk`), governance hygiene (`governancePolicyOk`), weighted
  intervals (`utilityLower`, `utilityUpper`, `robustlyDominates`,
  `weightedFrontier`, `weightedChosenDominatedBy`), and runtime reconciliation
  (`runtimeIssues`) are executable and example-tested;
- weighted options and architecture variants are validated by
  `tradeStudyProblems` (`variantStudy_well_formed`,
  `variantStudy_strict_accepted`, `mismatchedVariant_reported`,
  `mismatchedVariant_not_accepted` in `Architecture/Examples/Assurance.lean`),
  and weighted/partial scores use integer `Nat` intervals without probability
  or discounting;
- strict policy tests in `Architecture/Examples/Assurance.lean` cover
  `verifiedArchitecture`, variants, missing security/module/lifecycle/
  threshold/replica coverage, self-connectors, and mixed measurements.

## Limits and trust boundary

- **Trusted evidence.** Provenance validation checks source declaration,
  version match, and freshness; it does not prove the source is honest, the
  measurement is true, or the artifact implements the model. A properly sourced,
  version-matched, fresh `pass` can make a goal satisfied in the formal sense.
  `observed` affects only quantitative thresholds, not goal status.
- **Trusted runtime observations.** Observations are caller-supplied input to
  `runtimeIssues`, which reports `RuntimeIssue` constructors `unknownComponent`,
  `unknownUnit`, `unplacedObservation`, `versionMismatch`, and `missingComponent`.
  The library does not authenticate telemetry or prove that observations reflect
  the running system; `runtimeReconciliationReport` combines
  `architectureValid` with an empty issue list.
- **Finite model and no extraction.** All checks operate on the submitted
  `Architecture` or `TradeStudy`. There is no source/import-graph extraction,
  no artifact-to-model trace semantics, and no claim that the description
  matches a deployed system.
- **Bounded module cycle search.** `hasDependencyCycleFrom` starts from a
  module's one-step successors and expands via `reachableWithin` at most
  `A.modules.length + 1` times. It checks cycles among declared modules and
  ignores external dependencies.
- **Skeleton layer semantics.** Port contracts compare name, major, and minor
  only (same name and major, client minor ≤ server minor). Deployment checks
  replica counts over distinct declared failure domains, environment/domain
  presence, and `differentUnits`/`differentDomains` separation; it is not an
  availability or regional topology model. Security checks classification ranks
  against clearances and approved cross-zone gateways; it is not
  authentication, authorization, or a threat model. Quantitative checks
  compare integer `Nat` thresholds against recorded observed values (every
  provenance-valid passing assessment, with missing observations or measured
  values reported); there are no distributions, SLO arithmetic, or
  probabilistic models. Weighted utility uses missing scores/weights as zero
  and robust dominance requires distinct IDs, `utilityLower` of the better
  option at least `utilityUpper` of the worse option, and strictly greater
  upper utility for the better option; there is no probability or discounting.
- **JSON and CLI.** `Architecture/IO/Json.lean` uses derived `ToJson`/`FromJson`
  codecs with `mergeArchitectureDefaults` and `mergeTradeStudyDefaults` to fill
  omitted optional fields; required array-element fields remain required.
  Parsing, default merging, encoding, and CLI exit behavior are exercised by
  fixtures, but there is no general JSON round-trip theorem. JSON Schemas are
  documentation and tooling; the Lean validation/policy predicates and gate
  reports are authoritative. See
  [JSON, CLI, and Policy Profiles](06-json-cli-policy.md) and [Extending the Library](08-extending.md).
- **Policy profile as finite configuration.** `PolicyProfile` is a finite
  record of flags and minimum counts (`minimal`, `standard`, `strict`).
  `policyViolations` and `gateReport` evaluate exactly that configuration; a
  profile is not a new axiom, and `PolicyProfile.strict` does not alter
  `Holds` or `WellFormed`.
- **`Aligned` vacuity.** `Aligned A` is vacuously true when `A.goals` is empty.
  Kernel `substantive` rejects empty descriptions, validation includes kernel
  violations, `archOk` requires `kernelOk`, and gate acceptance requires
  validation, `archOk`, and policy; the combined path therefore rejects empty
  descriptions.
- **No deductive completeness.** The library decides a finite fragment over
  supplied structures and evidence. It does not provide a complete proof system
  for arbitrary architecture properties, program behavior, or arithmetic, and
  conclusions about unmodeled properties, metric quality, external
  artifact-to-model mapping, or goals outside the declared goal set are outside
  the contract. See [Coverage](05-coverage.md) for the field-guide comparison.

## Related documents

See [Consistency and Independence](02-consistency-and-independence.md), [Evidence and Trade-offs](04-evidence-and-tradeoffs.md), and [API Reference](07-api-reference.md).
