# Evidence, Alignment, and Trade-offs

This document specifies provenance-filtered assessments, goal status, diagnostics, alignment, quantitative thresholds, and trade-study analysis. See [The Kernel Axioms](01-axioms.md) and [JSON, CLI, and Policy Profiles](06-json-cli-policy.md) for adjacent layers.
## 1. Assessments and provenance

An `Assessment` (`Architecture/Kernel/Syntax.lean`, semantics in
`Architecture/Semantics/Evidence.lean`) has required fields `scenario : Id`,
`verdict : Verdict` (`pass`, `fail`, `unknown`), `source : Id`,
`artifactVersion : Nat`, `recordedAt : Nat`, and optional fields
`expiresAt : Option Nat := none`, `observed : Option Nat := none`,
`observedUnit : Option Id := none`, `artifactDigest : Option String := none`,
`commit : Option String := none`, `issuer : Option String := none`, and
`signature : Option String := none`. `observed` and `observedUnit` feed
quantitative thresholds, not goal status. Strict policy additionally requires
`expiresAt`, `artifactDigest`, `commit`, and `issuer`; those are declared
metadata checked for presence, not cryptographically verified signatures or
digests. Provenance functions in `Evidence.lean` are
`evidenceSourceDeclared`, `assessmentFresh`, `assessmentProvenanceValid`,
`invalidAssessments`, and `scenarioAssessments`.
`assessmentFresh A a` requires `a.recordedAt <= A.asOf` and, when
`a.expiresAt = some expiry`, `A.asOf <= expiry`. `assessmentProvenanceValid A a`
conjoins `evidenceSourceDeclared A a.source`, `a.artifactVersion == A.modelVersion`,
and `assessmentFresh A a`. `scenarioAssessments A sid` keeps only assessments for
`sid` with valid provenance; all verdict and goal semantics use that filtered
list. `invalidAssessments A` lists ignored records, and
`mem_invalidAssessments_iff` proves `a ∈ invalidAssessments A ↔ a ∈ A.assessments
∧ assessmentProvenanceValid A a = false`. Validation reports each ignored
assessment as `.invalidConstraint .invalidProvenance a.scenario`; an undeclared
source also yields `.danglingReference .assessment source`.

In `Architecture.Examples.Validation`, `staleAssessmentArchitecture` sets
`asOf := 300` while its assessment expires at `200`; `staleAssessment_validation_problem`
reports the provenance problem, `staleAssessment_ignored` reports
`Issue.goalUnverified "checkout-correctness"`, and `staleAssessment_not_ok`
proves `archOk = false`.
## 2. Scenario verdicts and goal status

Using only provenance-valid assessments, `hasPass A sid` and `hasFail A sid`
test for the respective verdict; `evidenceConflict A sid` is
`hasPass A sid && hasFail A sid`; `scenarioSatisfied A sid` is
`hasPass A sid && !hasFail A sid`; `scenarioUnverified A sid` is
`!hasPass A sid && !hasFail A sid`. Missing, `unknown`, and provenance-invalid
assessments never count as success. The reflection theorems are
`scenarioSatisfied_iff`, `scenarioUnverified_iff`, and `evidenceConflict_iff`.

For a goal `gid`, `scenariosForGoal A gid` selects attached scenarios;
`goalHasFailure` holds if any attached scenario has a failure; `goalHasAllPass`
holds if there is at least one attached scenario and every one is satisfied.
`goalStatus A gid` returns `.violated` if `goalHasFailure`, else `.satisfied` if
`goalHasAllPass`, else `.unverified`:

| `GoalStatus` | Condition | Interpretation |
|---|---|---|
| `violated` | Some attached scenario has a provenance-valid `fail`, even if another passes | Contradicted by recorded evidence |
| `satisfied` | At least one attached scenario, no failures, and every attached scenario is `scenarioSatisfied` | Aligned under recorded evidence |
| `unverified` | No failure, but not every scenario is satisfied (missing, only `unknown`, invalid/stale, or no scenario) | Alignment not established |

`goalMisaligned A gid` is `!goalSatisfied A gid`, covering `violated` and
`unverified`. `allGoalsSatisfied A` quantifies `goalSatisfied` over `A.goals`;
`misalignedGoals`, `violatedGoals`, and `unverifiedGoals` return goal IDs.
Propositional wrappers are `ScenarioSatisfied`, `EvidenceConflict`,
`GoalSatisfied`, `GoalViolated`, `GoalUnverified`, `GoalMisaligned`, `Aligned`,
and `PrebuildReady`. Theorems `goalStatus_satisfied_iff`,
`goalStatus_violated_iff`, `goalStatus_unverified_iff`, `goalMisaligned_iff`,
and `allGoalsSatisfied_iff` characterize statuses and alignment;
`mem_misalignedGoals`, `mem_violatedGoals`, and `mem_unverifiedGoals`
characterize goal lists. `PrebuildReady A` is `WellFormed A` with no violated
declared goal and no declared evidence conflict; it allows unverified goals.
## 3. Diagnostics and reflection

`Issue` (`Architecture/Semantics/Diagnostics.lean`) has five constructors.
`diagnosticIssues A` emits kernel violations, evidence conflicts, violated
goals, unverified goals, then cross-owner reads.

| `Issue` | `IssueHolds A` | Producer |
|---|---|---|
| `axiomViolation ax` | `ax ∈ kernelAxioms ∧ ¬ Holds ax A` | `kernelViolations` |
| `evidenceConflict sid` | declared scenario `sid` with `EvidenceConflict A sid` | `evidenceConflicts` |
| `goalViolated gid` | declared goal `gid` with `GoalViolated` | `violatedGoals` |
| `goalUnverified gid` | declared goal `gid` with `GoalUnverified` | `unverifiedGoals` |
| `crossOwnerRead reader store owner` | a read by `reader` of `store` owned by `owner ≠ reader` | `crossOwnerReads` |

`crossOwnerRead` is an advisory warning: the kernel forbids non-owner writes,
not non-owner reads. Invalid assessments are not `Issue` constructors;
`invalidAssessments` and validation report them. `archOk A` is
`kernelOk A && allGoalsSatisfied A`.

| Theorem | Statement |
|---|---|
| `diagnosticIssues_sound` | `i ∈ diagnosticIssues A → IssueHolds A i` |
| `kernelViolation_reported`, `evidenceConflict_reported`, `misalignedGoal_reported` | Every violated axiom, conflicting declared scenario, and misaligned goal is reported |
| `mem_axiomViolation_issue_iff`, `mem_evidenceConflict_issue_iff`, `mem_goalViolated_issue_iff`, `mem_goalUnverified_issue_iff`, `mem_crossOwnerRead_iff` | Exact membership characterizations |
| `archOk_eq_true_iff` | `archOk A = true ↔ WellFormed A ∧ Aligned A` |
| `clean_implies_wellFormed_and_aligned` | `diagnosticIssues A = [] → WellFormed A ∧ Aligned A` |
| `wellFormed_and_aligned_implies_archOk` | `WellFormed A → Aligned A → archOk A = true` |
| `prebuildReady_of_compact` | `kernelOk = true → violatedGoals = [] → evidenceConflicts = [] → PrebuildReady A` |

An empty `diagnosticIssues` list is stronger than `archOk`: it also excludes
advisory cross-owner reads.
## 4. Alignment and the gate boundary

`Aligned A` means `∀ g ∈ A.goals, GoalSatisfied A g.id`. `archOk` is kernel
well-formedness plus alignment under provenance-valid recorded evidence; it
excludes structural validation and policy. `gateReport P A` returns an
`ArchitectureGateReport` with `profile`, `architectureValid`, `kernelOk`,
`aligned`, `archOk`, `validationProblems`, `diagnosticIssues`, `invalidAssessments`,
`policyViolations`, and `accepted`:

```lean
theorem gateReport_accepted_iff (P : PolicyProfile) (A : Architecture) :
    (gateReport P A).accepted = true ↔
      architectureValid A = true ∧ archOk A = true ∧ policyViolations P A = []
```

A raw architecture can satisfy `archOk` while failing validation, and a valid
architecture can fail policy. Under every profile, acceptance requires
validation, `archOk`, and an empty policy-violation list; profiles, coverage
rules, and the CLI are specified in
[JSON, CLI, and Policy Profiles](06-json-cli-policy.md).
## 5. Trade-study semantics

A `TradeStudy` (`Architecture/Semantics/Tradeoffs.lean`) has
`architecture : Architecture`, `options : List DesignOption := []`,
`chosen : Option Id := none`, `goalWeights : List GoalWeight := []`,
`weightedOptions : List WeightedOption := []`, and
`variants : List OptionVariant := []`. `DesignOption` has `id : Id` and
`satisfies : List Id`; `GoalWeight` has `goal : Id`, `weight : Nat`;
`PartialScore` has `goal : Id`, `low : Nat`, `high : Nat`; `WeightedOption`
has `optionId : Id`, `scores : List PartialScore`; `OptionVariant` has
`optionId : Id`, `architecture : Architecture`.

`optionById S oid` finds the first option with ID `oid`; `chosenOption S`
resolves `S.chosen` through it. `optionSatisfies o gid` tests membership in
`o.satisfies`. `optionFullyAligned` checks all declared goals,
`optionRequiredAligned` checks `requiredGoals` (priority not `optional`), and
`optionCriticalAligned` checks `criticalGoals` (priority `critical`);
`chosenFullyAligned`, `chosenRequiredAligned`, and `chosenCriticalAligned`
return `false` when no chosen option resolves. Propositional counterparts are
`OptionFullyAligned`, `OptionRequiredAligned`, `OptionCriticalAligned`,
`ChosenFullyAligned`, `ChosenRequiredAligned`, and `ChosenCriticalAligned`.
`goalsSatisfied_eq_true_iff`, `option*Aligned_eq_true_iff`, and
`chosen*Aligned_iff_exists` characterize these flags; `Examples.Tradeoffs`
lemmas `report_chosen_*_aligned_iff` restate them for `analyzeTradeStudy`.

| Predicate | Meaning |
|---|---|
| `achievable S gid` | Some explored option satisfies `gid` |
| `compatible S gid hid` | Some explored option satisfies both goals |
| `infeasibleGoal S gid` | No explored option satisfies `gid` (a gap) |
| `forcedTradeoff S gid hid` | Both goals are individually achievable but not jointly achievable |
| `dominates S better worse` | Every declared goal satisfied by `worse` is satisfied by `better`, and `better` satisfies at least one declared goal `worse` does not |
| `sacrificedGoals S o` | Declared goal IDs not satisfied by `o` |

`dominates` quantifies only over `S.architecture.goals`; undeclared IDs in a raw
`satisfies` list are ignored for dominance and sacrifice. Strict dominance is
irreflexive, so an option never dominates itself and an option satisfying no
goals cannot strictly dominate. `achievable`, `compatible`, and `forcedTradeoff`
inspect raw `satisfies` lists; validation rejects undeclared goal IDs
(`.unknownSatisfiedGoal`) and duplicates (`.duplicateSatisfiedGoal`).
Reflection theorems: `dominates_eq_true_iff`, `achievable_eq_true_iff`,
`compatible_eq_true_iff`, `infeasibleGoal_eq_true_iff`,
`forcedTradeoff_eq_true_iff`, `mem_sacrificedGoals_iff`,
`mem_chosenDominatedBy_iff`.
### Duplicate option IDs
`chosenDominatedBy S` filters `S.options` only by `dominates S o chosen` and
maps to option IDs without filtering by ID inequality. With duplicate option
IDs, a same-ID option with a strictly stronger `satisfies` set is reported as a
dominator. Validation rejects duplicate option IDs with
`TradeStudyProblem.duplicateOption`, but raw report functions still evaluate
unvalidated input. `Architecture.Examples.Validation.duplicateOptionStudy` has
two options with ID `"dup"`; `duplicateOption_reported` proves
`.duplicateOption "dup" ∈ tradeStudyProblems`, `duplicateOption_not_well_formed`
proves `tradeStudyWellFormed = false`, and `duplicateOption_dominator_not_hidden`
proves `(analyzeTradeStudy duplicateOptionStudy).chosenDominatedBy = ["dup"]`.
`chosenOption` resolves the first matching option.
### Trade-study validation and variants
`tradeStudyProblems S` (`Architecture/Semantics/Validation.lean`) wraps
architecture problems as `.architecture` and reports `duplicateOption`,
`chosenNotFound`, `unknownSatisfiedGoal`, `duplicateSatisfiedGoal`,
`duplicateGoalWeight`, `unknownWeightedGoal`, `duplicateWeightedOption`,
`unknownWeightedOption`, `unknownScoreGoal`, `invalidScoreInterval`,
`invalidConstraint` (for example `.invalidConstraint .duplicateScore goal`),
`duplicateVariant`, `unknownVariant`, `missingVariant`, `variantArchitecture`,
and `variantSatisfactionMismatch`. `optionCoverageShortfall` is emitted by
policy (`optionCoverageProblems`), not by base `tradeStudyProblems`.
`tradeStudyWellFormed S` is `(tradeStudyProblems S).isEmpty`;
`TradeStudyWellFormed S` is its propositional wrapper, and `CheckedTradeStudy`
/ `checkTradeStudy` carry a proof of `tradeStudyProblems value = []`. The
entry-point theorems are `tradeStudyWellFormed_eq_true_iff`,
`checkTradeStudy_ok_iff`, and `checkTradeStudy_ok_sound`.

`derivedSatisfiedGoals A` lists declared goals whose `goalSatisfied A g.id` is
true under `A`'s provenance-valid evidence. `variantMismatches S v` is the
deduplicated symmetric difference between the option's `satisfies` list and the
variant's derived satisfied goals (empty if the option ID is unknown). Variants
are checked when supplied: `variantProblems` rejects duplicate and unknown
variant option IDs, requires a variant for every option whenever `S.variants`
is non-empty, validates each variant architecture via `.variantArchitecture`,
and reports mismatches via `.variantSatisfactionMismatch`. With `variants = []`,
base well-formedness accepts the study; `PolicyProfile.strict`
(`requireOptionVariants = true`) adds `.missingVariant` per option and
`minTradeOptions` enforces option count. Variants are checked descriptions, not
runtime deployments or proofs of extraction fidelity.
## 6. Quantitative thresholds and weighted intervals

`ScenarioThreshold` attaches an integer comparison (`atLeast`, `atMost`,
`equal`) and target to a scenario. `thresholdFor A sid` returns the first
declared threshold for `sid`; `thresholdMet t value` evaluates the comparison.
`quantitativeIssues A` checks every declared threshold against all
provenance-valid passing assessments for its scenario:

| `ThresholdIssue` | Condition |
|---|---|
| `missingObservation scenario` | No provenance-valid passing assessment exists; a failing assessment does not establish compliance |
| `missingMeasuredValue scenario` | A passing assessment has `observed = none` |
| `missingMeasuredUnit scenario unit` | A passing assessment has `observedUnit = none` |
| `unitMismatch scenario expected actual` | The observed unit differs from the threshold unit |
| `thresholdViolation scenario observed` | A passing assessment has `observed = some v` and `thresholdMet` is false |

Every provenance-valid pass must carry a measured value and unit meeting the threshold. One measured pass does not excuse another pass with `observed = none`.
`noObservedValue` (`Architecture.Examples.Quantitative`) proves
`[.missingMeasuredValue "checkout-latency"]`, and
`mixedMeasurementArchitecture` (`Architecture.Examples.Assurance`) adds an
unmeasured pass alongside the base measured pass, proving the same result in
`mixed_pass_reports_missing_measurement`. `quantitativeOk A` is
`quantitativeIssues A = []`. `requireQuantitativeTargets` adds these issues to
policy and checks threshold count coverage:
`coverageCheck .scenarioThresholds A.scenarios.length A.scenarioThresholds.length`.

Weighted analysis (`Architecture/Semantics/Weighted.lean`) is separate from the
Boolean report and uses `Nat` intervals, with no probabilities.
`goalWeightFor`, `weightedOptionFor`, and `partialScoreFor` perform lookup;
`utilityLower` and `utilityUpper` sum `low * weight` and `high * weight` over
declared goals, with missing scores or weights contributing zero.

```lean
def robustlyDominates (S : TradeStudy) (better worse : Id) : Bool :=
  (better != worse) &&
  (utilityLower S better >= utilityUpper S worse) &&
  (utilityUpper S better > utilityUpper S worse)
def weightedChosenDominatedBy (S : TradeStudy) : List Id
def weightedFrontier (S : TradeStudy) : List Id
```

`weightedChosenDominatedBy` lists options robustly dominating the resolved
chosen option (empty when none resolves); `weightedFrontier` lists options not
robustly dominated by any explored option. Strictness keeps identical intervals
and upper-utility ties in the frontier. Both outputs appear in
`TradeStudyGateReport`.
## 7. Trade report

`analyzeTradeStudy S : TradeReport` (`Architecture/Semantics/TradeReport.lean`)
returns:

| Field | Definition | Meaning |
|---|---|---|
| `chosen` | `S.chosen` | Recorded chosen option ID |
| `hasChosenOption` | `(chosenOption S).isSome` | Chosen ID resolves to an explored option |
| `chosenFullyAligned`, `chosenRequiredAligned`, `chosenCriticalAligned` | `chosen*Aligned S` | Alignment over all, non-optional, and critical goals |
| `chosenDominatedBy` | `chosenDominatedBy S` | Explored options strictly dominating the chosen option, without ID filtering |
| `sacrificedGoals` | `sacrificedByChosen S` | Declared goals not satisfied by the chosen option; empty when none resolves |
| `infeasibleGoals` | `infeasibleGoalIds S` | Declared goals achieved by no explored option |
| `forcedTradeoffs` | `forcedTradeoffPairs S` | Ordered pairs of individually achievable but jointly unachievable goals |
| `criticalConflicts` | `criticalConflictPairs S` | Ordered pairs of critical goals that are forced trade-offs |

`forcedTradeoffPairs` and `criticalConflictPairs` use `goalPairs`, emitting
both orientations `(g, h)` and `(h, g)` for distinct declared goals; consumers
needing an unordered view canonicalize pairs. Membership is characterized by
`mem_forcedTradeoffPairs_iff`, `mem_criticalConflictPairs_iff` (including
criticality), `mem_chosenDominatedBy_iff`, `mem_sacrificedGoals_iff`, and
`mem_sacrificedByChosen_iff`.
## 8. Worked examples

`Architecture/Examples/Tradeoffs.lean` defines `tradeArchitecture` with
`latency` (critical), `cost` (critical), and `audit` (optional):

| Study | Options and choice | Proved findings |
|---|---|---|
| `overconstrainedStudy` | `cacheOnly : {latency}`, `budgetOnly : {cost, audit}`; chosen `budgetOnly` | `("latency","cost") ∈ criticalConflicts`; `chosenCriticalAligned = false`; `ForcedTradeoff` for `latency`/`cost`; `Compatible` for `cost`/`audit` |
| `dominatedStudy` | `weak : {latency, cost}`, `strong : {latency, cost, audit}`; chosen `weak` | `chosenDominatedBy = ["strong"]`; `sacrificedGoals = ["audit"]`; `chosenCriticalAligned = true`, `chosenFullyAligned = false` |
| `alignedStudy` | Same options; chosen `strong` | All alignment flags true; `chosenDominatedBy = []`; `sacrificedGoals = []` |
| `infeasibleStudy` | Only `weak : {latency, cost}`; chosen `weak` | `infeasibleGoals = ["audit"]`, `forcedTradeoffs = []` (a gap, not a conflict) |

`Architecture/Examples/Validation.lean` proves
`valid_overconstrained_trade_study` (well-formedness does not exclude critical
conflicts), the duplicate-option behavior above, `.unknownSatisfiedGoal "only"
"ghost-goal"` for `unknownGoalStudy`, `.chosenNotFound "missing"` for
`missingChosenStudy`, and `.danglingReference .portContract "missing-port"` for
`danglingContractArchitecture`.

`Architecture/Examples/Assurance.lean` provides these witnesses:

- `verifiedArchitecture` is valid, has no `PolicyProfile.strict` violations,
  and is strict-accepted (`verifiedArchitecture_valid`,
  `verifiedArchitecture_strict_accepted`, `verifiedArchitecture_strict_no_violations`).
- `variantStudy` pairs options `latencyOnly` and `costAudit` with
  `latencyOnlyVariant` and `costAuditVariant`; `latencyOnly_derived` and
  `costAudit_derived` prove `derivedSatisfiedGoals` are `["latency"]` and
  `["cost", "audit"]`. It is well formed and strict-accepted
  (`variantStudy_well_formed`, `variantStudy_strict_accepted`).
- `mismatchedVariantStudy` adds `"cost"` to the `latencyOnly` option;
  `mismatchedVariant_reported` proves `.variantSatisfactionMismatch
  "latencyOnly" "cost"` and `mismatchedVariant_not_accepted` proves rejection.
- `verifiedWithoutSecurity` and related cases prove strict rejection for
  missing security assignments, thresholds, modules, lifecycle records, and
  replica policies. `mixedMeasurementArchitecture` proves the mixed
  measured/unmeasured pass case. `baseArchitecture` is minimal-accepted and
  standard-rejected for a missing decision record (`base_minimal_gate_accepted`,
  `base_standard_gate_rejected`, `base_standard_missing_record`).

Subsystem example namespaces (`Architecture.Examples.Modules`, `.Contracts`,
`.Deployment`, `.Security`, `.Quantitative`, `.Governance`, `.Runtime`,
`.Weighted`) contain `decide`-checked facts; see [API Reference](07-api-reference.md).
## 9. Limits

- **Evidence truth is assumed.** Provenance validation checks declared source,
  model version, and the time window at `asOf`, not authenticity or
  correspondence to the real system. Strict policy requires expiry and
  `artifactDigest`/`commit`/`issuer` metadata, but the CLI does not verify
  signatures or recompute artifact digests. The CLI overrides model `asOf` with
  trusted `--as-of`.
- **Raw inputs remain raw.** `archOk` excludes validation and policy; use
  `checkArchitecture`, `checkTradeStudy`, or gate reports when validation or
  policy is required. Duplicate option IDs are validation errors; raw
  `chosenOption` picks the first match and raw `chosenDominatedBy` reports
  same-ID dominators.
- **Weighted analysis is not expected utility.** Bounds use `Nat` arithmetic
  with missing values contributing zero; there are no probabilities,
  discounting, continuous utilities, sensitivity analysis, or weighted
  alignment thresholds.
- **Variants are optional unless policy requires them.** Base validation checks
  variants only when supplied; strict policy requires variant coverage and
  option count. Variant architectures are checked descriptions.
- **Quantitative checks are integer comparisons on recorded observations.**
  Every provenance-valid pass must be measured, declare a unit, and meet the
  target; strict policy requires the observed unit to match the threshold unit.
  There is no unit conversion, tolerance model, or measurement distribution.
- **Trade conclusions are relative to the finite explored option set.**
  Infeasible means no explored option achieves the goal; forced trade-off means
  no explored option achieves both. Only the listed entry points and core
  predicates have general reflection theorems; see
  [Soundness and Limits](03-soundness-and-limits.md).
