# Soundness and Limits

This page lists what the Lean development proves, what it checks executably, and what stays outside the model.

## Proved

### Kernel reflection

`Holds ax A` is `checkAxiom ax A = true`. `WellFormed A` means every axiom in `kernelAxioms` holds.

```lean
theorem kernelOk_eq_true_iff (A : Architecture) :
    kernelOk A = true ↔ WellFormed A
theorem mem_kernelViolations {A : Architecture} {ax : KernelAxiom} :
    ax ∈ kernelViolations A ↔ ax ∈ kernelAxioms ∧ ¬ Holds ax A
theorem kernelViolations_eq_nil_iff (A : Architecture) :
    kernelViolations A = [] ↔ WellFormed A
```

`kernelViolations A` therefore has no false positives or false negatives for the ten kernel predicates. `wellFormed_holds` extracts any axiom from `WellFormed`, and `kernelViolation_reported` puts every violation in `diagnosticIssues`.

### Evidence and diagnostics

`assessmentProvenanceValid A a` requires three things: `a.source` is declared in `A.evidenceSources`, `a.artifactVersion = A.modelVersion`, and `assessmentFresh A a` holds. Freshness requires `a.recordedAt <= A.asOf`, and when `a.expiresAt = some e`, `A.asOf <= e`.

```lean
theorem mem_invalidAssessments_iff {A : Architecture} {a : Assessment} :
    a ∈ invalidAssessments A ↔
      a ∈ A.assessments ∧ assessmentProvenanceValid A a = false
```

`scenarioAssessments` filters by scenario and valid provenance. Goal status, conflicts, and diagnostics only use that filtered list.

Diagnostics have soundness and completeness results:

- `diagnosticIssues_sound`: membership implies `IssueHolds A i`.
- `kernelViolation_reported`, `evidenceConflict_reported`, `misalignedGoal_reported`, and `mem_crossOwnerRead_iff` cover the reported issue kinds.
- `archOk_eq_true_iff`: `archOk A = true ↔ WellFormed A ∧ Aligned A`.
- `clean_implies_wellFormed_and_aligned` and `wellFormed_and_aligned_implies_archOk` connect empty issue lists to kernel and goal state.

`diagnosticIssues A = []` also excludes advisory `crossOwnerRead` warnings. `archOk` ignores those warnings by design.

### Trade studies

Basic predicates reflect their declarative forms:

```lean
theorem achievable_eq_true_iff (S : TradeStudy) (gid : Id) :
    achievable S gid = true ↔ Achievable S gid
theorem compatible_eq_true_iff (S : TradeStudy) (gid hid : Id) :
    compatible S gid hid = true ↔ Compatible S gid hid
theorem forcedTradeoff_eq_true_iff (S : TradeStudy) (gid hid : Id) :
    forcedTradeoff S gid hid = true ↔ ForcedTradeoff S gid hid
theorem dominates_eq_true_iff (S : TradeStudy) (better worse : DesignOption) :
    dominates S better worse = true ↔ Dominates S better worse
```

The same reflection pattern covers `infeasibleGoal`, `goalsSatisfied`, option alignment, chosen-option alignment, and report membership. Membership theorems cover `forcedTradeoffPairs`, `criticalConflictPairs`, `chosenDominatedBy`, `sacrificedGoals`, and `sacrificedByChosen`.

`chosenDominatedBy` does not filter by option ID. Validation rejects duplicate option IDs, and `duplicateOption_dominator_not_hidden` covers that case. Strict dominance is irreflexive.

### Validation and gate entry points

| Theorem | Statement |
|---|---|
| `architectureValid_eq_true_iff` | `architectureValid A = true ↔ architectureValidationProblems A = []` |
| `checkArchitecture_ok_iff` | `(∃ c, checkArchitecture A = .ok c) ↔ architectureValid A = true` |
| `checkArchitecture_ok_sound` | `checkArchitecture A = .ok c → c.value = A ∧ architectureValidationProblems A = []` |
| `checkedArchitecture_kernelOk` | `kernelOk c.value = true` |
| `tradeStudyWellFormed_eq_true_iff` | `tradeStudyWellFormed S = true ↔ tradeStudyProblems S = []` |
| `checkTradeStudy_ok_iff` | `(∃ c, checkTradeStudy S = .ok c) ↔ TradeStudyWellFormed S` |
| `checkTradeStudy_ok_sound` | `checkTradeStudy S = .ok c → c.value = S ∧ tradeStudyProblems S = []` |
| `gateReport_accepted_iff` | `(gateReport P A).accepted = true ↔ architectureValid A = true ∧ archOk A = true ∧ policyViolations P A = []` |
| `tradeStudyGateReport_accepted_iff` | `(tradeStudyGateReport P S).accepted = true ↔ tradeStudyProblems S = [] ∧ tradeStudyPolicyProblems P S = []` |

These theorems connect gate acceptance to executable problem lists. They do not give an independent declarative specification for every `ValidationProblem` or `PolicyViolation` constructor.

## Executable checks without full reflection

`Modules`, `Contracts`, `Deployment`, `Security`, `Quantitative`, `Governance`, `Weighted`, and `Runtime` provide decidable checks with `decide` examples:

- module layer direction, bounded cycle detection
- contract compatibility
- replica deficits, separation violations, environment and failure-domain coverage, production failure-domain coverage
- data-access classification, clearance, cross-zone gateways, trust downgrades
- thresholds, missing observations, missing values, unit checks, unit mismatches
- accepted decisions, links, waivers, lifecycle, migrations
- weighted intervals and robust dominance
- placement coverage, per-component versions and digests, environment mismatches, duplicate and conflicting observations, provenance, freshness
- variant consistency and weighted options through `tradeStudyProblems`

Strict policy tests cover the reference model, variants, coverage shortfalls, self-connectors, and mixed measurements.

## Boundaries

- **Evidence:** the library checks source declaration, version, freshness, expiry fields, and binding fields. Strict policy requires `expiresAt`, `artifactDigest`, `commit`, and `issuer`. It does not verify signatures, hash artifact bytes, contact an attestation service, or prove the measurement is true.
- **Runtime observations:** observations are caller input. `runtimeIssuesFor` checks declared placements, per-component `ComponentArtifact` versions and digests, environment labels, duplicate or conflicting pairs, source presence, timestamps, and staleness. It does not authenticate telemetry.
- **Model extraction:** there is no source, import-graph, IaC, OpenAPI, C4, or Backstage extractor. The model need not match a deployed system.
- **Module cycles:** `hasDependencyCycleFrom` expands from one-step successors for at most `A.modules.length + 1` steps. It only checks declared modules and dependencies.
- **Layer semantics:** port contracts compare name, major, and minor. Deployment checks labels, replicas, separation, and production failure domains; it is not an availability or topology model. Security checks classification ranks, zones, gateway metadata, and trust downgrades. It does not model authentication, authorization, transitive data flow, or threats. Thresholds compare integer values and units. There are no distributions or probability models. Weighted utility uses integer intervals with missing values as zero.
- **JSON and CLI:** unknown keys are rejected before default merging. Schemas are closed and validated by `scripts/check_schemas.py`. Reports include SHA-256 digests of input, model, and policy. There is no general JSON parser or round-trip theorem in Lean.
- **Policy, waivers, baselines:** `policyViolations` filters `rawPolicyViolations` through unexpired waivers matching rule and subject. Suppressed findings appear in `waivedPolicyViolations`. Baselines store SHA-256 fingerprints of validation, policy, and goal findings; kernel violations remain blocking. Baseline behavior is implemented in the CLI and tested there, not as a kernel rule.
- **Strict fields:** evidence binding fields, approver IDs, and signatures are declared metadata. The CLI does not verify cryptographic signatures or artifact contents.
- **Non-vacuity:** `Aligned A` is vacuously true when `A.goals` is empty. Kernel `substantive` rejects empty descriptions, validation includes kernel violations, and gate acceptance requires validation, `archOk`, and policy.
- **Deductive completeness:** the library decides a finite fragment over submitted structures and evidence. It does not prove arbitrary architecture properties, program behavior, or claims outside the declared goals and fields.
