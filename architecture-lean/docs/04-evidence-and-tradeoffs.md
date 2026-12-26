# Evidence, Alignment, and Trade-offs

The kernel tells you whether an architecture description is structurally sound. The next question is whether the claims in that description have support. This part of the library reads recorded evidence, turns it into goal statuses, combines those statuses with policy, and compares design options in a trade study.

## What an assessment is

An assessment is a small record attached to a scenario. It says that some source produced a verdict at a particular time for a particular model version. The required fields are `scenario`, `verdict`, `source`, `artifactVersion`, and `recordedAt`. The verdict is `pass`, `fail`, or `unknown`.

Optional fields carry more detail. `expiresAt` limits how long the evidence counts. `observed` carries a measured integer value for quantitative thresholds, and `observedUnit` names the unit. `artifactDigest`, `commit`, `issuer`, and `signature` record provenance metadata. Strict policy requires expiry and the digest, commit, and issuer fields. The CLI treats those as declared metadata. It checks that they are present; it does not verify signatures or compute artifact hashes.

Evidence validity is called provenance in the code. An assessment has valid provenance when its source appears in `evidenceSources`, its `artifactVersion` matches the model's `modelVersion`, its `recordedAt` is no later than `A.asOf`, and its optional `expiresAt` is no earlier than `A.asOf`.

The library separates fresh evidence from invalid evidence. `invalidAssessments A` lists assessments that fail provenance. `scenarioAssessments A sid` keeps only assessments for scenario `sid` that pass provenance. All higher-level evidence reasoning uses that filtered list. A stale pass is not treated as a weak pass; it is ignored, and validation reports an invalid-provenance problem. The stale example in `Architecture.Examples.Validation` sets `asOf` past the expiry and shows the goal becoming unverified and `archOk` becoming false.

## Verdicts and goal status

```mermaid
flowchart LR
    Raw["Raw Assessments"] --> Prov{"Provenance valid?\nsource declared &\nversion == modelVersion &\nrecordedAt <= asOf <= expiresAt"}
    Prov -->|"no"| Inv["invalidAssessments\n(ignored by goals)"]
    Prov -->|"yes"| Scen["scenarioAssessments"]
    Scen -->|"any fail"| Viol["Goal: VIOLATED"]
    Scen -->|"no fail & all scenarios pass"| Sat["Goal: SATISFIED"]
    Scen -->|"no pass yet / unknown"| Unv["Goal: UNVERIFIED"]
```

For a scenario, the library asks two simple questions. Is there a valid passing assessment? Is there a valid failing assessment? If both exist, the scenario has an evidence conflict. If there is a pass and no fail, the scenario is satisfied. If there is neither a pass nor a fail, the scenario is unverified. Missing assessments and `unknown` verdicts do not count as success.

A goal status is derived from its scenarios. If any attached scenario has a failure, the goal is `violated`. This is true even if another scenario passes, because the failure contradicts the goal. If there are no failures and at least one attached scenario, and every attached scenario is satisfied, the goal is `satisfied`. Otherwise the goal is `unverified`. The third case covers a goal with no scenario, a goal with only unknown verdicts, and a goal whose evidence is stale or invalid.

The functions `goalMisaligned` and `allGoalsSatisfied` turn those statuses into checks. A goal is misaligned when it is either violated or unverified. `allGoalsSatisfied` is true when every declared goal is satisfied. It is vacuously true when a model has no goals, which is why the kernel also requires `substantive`.

The propositions behind these functions are `ScenarioSatisfied`, `EvidenceConflict`, `GoalSatisfied`, `GoalViolated`, `GoalUnverified`, `GoalMisaligned`, `Aligned`, and `PrebuildReady`. The reflection theorems connect each proposition to its executable counterpart. `PrebuildReady` is a weaker precondition used by examples: it requires kernel well-formedness and no violated goals or evidence conflicts, but it allows goals that are still unverified.

## Diagnostics and the gate

`diagnosticIssues A` collects five kinds of `Issue`. It reports kernel violations, evidence conflicts, violated goals, unverified goals, and cross-owner reads. The first four are connected to the propositions above. A cross-owner read is a read performed by a component other than the store's recorded owner. The kernel allows reads by non-owners and reports them as advice. A policy can turn them into blocking issues.

Every reported issue satisfies `IssueHolds A i`, which is the soundness theorem `diagnosticIssues_sound`. The completeness direction is split into separate lemmas: every kernel violation, conflicting scenario, and misaligned goal is reported with the corresponding issue. `archOk A` is `kernelOk A && allGoalsSatisfied A`. The theorem `archOk_eq_true_iff` proves that `archOk` holds exactly when the model is well formed and aligned. An empty diagnostic list is stronger than `archOk` because it also excludes cross-owner warnings.

`archOk` is not the final gate. It does not check validation problems outside the kernel, and it does not check policy. `gateReport P A` builds the full report. It includes the profile, validation status, kernel status, alignment, `archOk`, validation problems, diagnostics, invalid assessments, unwaived policy violations, waived policy violations, and the final `accepted` flag. `gateReport_accepted_iff` states that acceptance means validation passed, `archOk` passed, and `policyViolations P A` is empty.

That separation matters when you debug a failure. A model can be kernel-valid and still fail validation because a module dependency points at an undeclared layer. It can pass validation and still fail `archOk` because a goal is unverified. It can pass both and still fail policy because a decision record is missing or a connector lacks a contract. The JSON report includes all of those layers separately so you can see which one blocked the gate.

## Trade studies

A trade study compares a finite set of design options against the goals of an architecture. A `TradeStudy` contains the `architecture`, a list of `options`, an optional `chosen` option ID, optional goal weights, optional weighted score intervals, and optional variant architectures.

Each `DesignOption` has an `id` and a `satisfies` list of goal IDs. The study does not discover these facts; you declare which goals each option achieves. Alignment checks compare those lists with the goals in the architecture. `optionFullyAligned` asks whether every declared goal is satisfied. `optionRequiredAligned` ignores optional goals. `optionCriticalAligned` considers only critical goals. The chosen option has corresponding checks, and they return false when `chosen` is missing or does not resolve to an option.

Two goals are achievable when some option satisfies each one. They are compatible when some option satisfies both. If each goal is achievable alone but no option satisfies both together, the pair is a forced trade-off. If no option satisfies a goal at all, the goal is infeasible. An infeasible goal is a gap in the explored option set, not necessarily a conflict between goals.

Pareto dominance is defined over the declared goal set. Option A dominates option B when every declared goal satisfied by B is also satisfied by A, and A satisfies at least one declared goal that B does not. That definition is strict enough to be irreflexive. An option with no satisfied goals cannot strictly dominate another option, and an option never dominates itself. Dominance ignores goal IDs in an option's `satisfies` list that are not declared in the architecture. Validation rejects those IDs separately.

`chosenDominatedBy` lists the options that dominate the chosen option. It deliberately does not filter by option ID. That means an unvalidated study with duplicate option IDs can report a same-ID dominator. The validation problem list rejects duplicate option IDs with `.duplicateOption`, and the duplicate-option example shows both the validation error and the raw report behavior.

## Variants and validation

A trade study can attach a concrete architecture variant to each option through `variants`. When variants are supplied, the library derives the goals satisfied by each variant's evidence and compares them with the option's `satisfies` list. A mismatch is reported as `variantSatisfactionMismatch`. The study validation also rejects a missing variant for an option whenever variants are used, duplicate variant option IDs, unknown variant option IDs, invalid variant architectures, and duplicate or unknown goals in option satisfaction lists.

Variants are optional in the base problem list. If `variants` is empty, a trade study can still be well formed. The strict policy profile turns on `requireOptionVariants`, which adds a missing-variant problem for each option, and `minTradeOptions` enforces a minimum number of options. A variant is a checked description, not evidence that a deployed system implements that option.

## Thresholds and weighted intervals

A `ScenarioThreshold` attaches a comparison to a scenario. The comparison is `atLeast`, `atMost`, or `equal`, and the target is a natural number. `quantitativeIssues` looks at every provenance-valid passing assessment for that scenario. If there is no passing assessment, it reports `missingObservation`. If a passing assessment has no measured value, it reports `missingMeasuredValue`. If it has no unit, it reports `missingMeasuredUnit`. If the unit does not match the threshold, it reports `unitMismatch`. If the value fails the comparison, it reports `thresholdViolation`.

Every passing assessment must carry a value that meets the threshold. One good measurement does not excuse another passing assessment that lacks a value or unit. The strict policy enables these checks and also checks that every scenario has a declared threshold.

Weighted analysis is separate from Boolean alignment. It uses natural-number intervals. A `GoalWeight` assigns an integer weight to a goal. A `PartialScore` gives a lower and upper bound for an option on a goal. `utilityLower` sums `low * weight` across declared goals, and `utilityUpper` sums `high * weight`. Missing scores or weights contribute zero.

`robustlyDominates S better worse` holds when the option IDs differ, the better option's lower utility is at least the worse option's upper utility, and the better option's upper utility is strictly greater. That strictness keeps identical intervals and upper-utility ties from being reported as dominance. `weightedChosenDominatedBy` reports options that robustly dominate the chosen option. `weightedFrontier` reports options not robustly dominated by another option. Both outputs are included in the trade-study gate report.

```text
Option utility intervals [utilityLower, utilityUpper] (from Examples.Weighted):

  a:  [0]                                           (robustly dominated by b and c)
  b:            [10 ======================== 20]    (frontier: overlaps c)
  c:                  [14 ==== 16]                  (frontier: overlaps b)
      +----+----+----+----+----+----+----+----+
      0    4    8   10   14   16   20
```

```mermaid
xychart-beta
    title "Weighted Utility Bounds (Examples.Weighted)"
    x-axis ["Option a", "Option b", "Option c"]
    y-axis "Weighted Utility" 0 --> 22
    bar [0, 10, 14]
    line [0, 20, 16]
```

## Reading a trade report

`analyzeTradeStudy S` returns a `TradeReport`. It records the chosen option ID and whether that ID resolves to an option. It carries the three alignment flags. It lists the chosen option's dominators, the declared goals sacrificed by the chosen option, the goals that no explored option satisfies, and the forced trade-off pairs. Critical conflicts are the subset of forced trade-offs where both goals are critical.

Forced trade-off pairs are ordered. If goals `a` and `b` are in conflict, the report contains both `(a, b)` and `(b, a)`. That makes membership easy to test for either orientation, but a consumer that wants unordered pairs should canonicalize them.

The example trade studies make the distinctions concrete. An overconstrained study has one option that achieves latency and another that achieves cost and audit, with no option achieving both. That produces a critical conflict between latency and cost. A dominated study has a weak option and a strictly stronger option, so the chosen weak option is dominated and sacrifices audit even though its critical goals pass. An aligned study chooses the stronger option and has no dominators or sacrifices. An infeasible study has a goal achieved by no option, which appears as a gap rather than a conflict.

## A note on evidence truth

Everything in this layer depends on the assessments you supply. The library checks that an assessment names a declared source, matches the model version, falls inside the verification time window, and satisfies whatever binding fields strict policy requires. It does not check that the source ran the test, that the artifact matches the digest, that the timestamp came from a trusted clock, or that the verdict is correct. The CLI reduces the risk of stale evidence by replacing the model's `asOf` with the trusted `--as-of` value. It does not make the evidence true. If you need authenticity rather than consistency, pair the model with a signed CI attestation and verify that attestation outside this checker.
