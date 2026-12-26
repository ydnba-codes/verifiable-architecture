# 3. Evidence, Trade-Offs & Policies

Structural validity only tells you the description makes sense. This chapter covers how recorded evidence determines goal alignment, how trade studies rank competing designs, and how policies, waivers, and baselines control what blocks a build.

---

## Provenance & Three-Valued Goal Logic

Every `Assessment` attaches a `verdict` (`pass`, `fail`, `unknown`), `source`, `artifactVersion`, and `recordedAt` to a scenario—plus optional `expiresAt`, `observed`, `observedUnit`, `artifactDigest`, `commit`, `issuer`, and `signature`.

Before any goal is judged, **provenance filtering** (`assessmentProvenanceValid`) drops untrusted records:

1. `source ∈ A.evidenceSources`
2. `artifactVersion == A.modelVersion`
3. `recordedAt ≤ A.asOf` and (when present) `A.asOf ≤ expiresAt`

Ignored records land in `invalidAssessments` and raise an `invalidProvenance` validation problem. A stale pass never silently counts as green.

```mermaid
flowchart LR
    Raw["Raw Assessments"] --> Prov{"Provenance valid?\nsource declared &\nversion == modelVersion &\nrecordedAt <= asOf <= expiresAt"}
    Prov -->|"no"| Inv["invalidAssessments\n(excluded from goals)"]
    Prov -->|"yes"| Scen["scenarioAssessments"]
    Scen -->|"any fail (incl. conflict)"| Viol["Goal: VIOLATED"]
    Scen -->|"no fail & all scenarios pass"| Sat["Goal: SATISFIED"]
    Scen -->|"missing pass / unknown only"| Unv["Goal: UNVERIFIED"]
```

| Scenario `hasPass` | Scenario `hasFail` | Meaning |
|---|---|---|
| `true` | `false` | `ScenarioSatisfied` |
| `true` | `true` | `EvidenceConflict` (treated as failure) |
| `false` | `true` | Failed |
| `false` | `false` | Unverified |

### Diagnostics vs. `archOk` vs. `gateReport`

Three layers compose cleanly so you can pinpoint *why* a run failed:

- `diagnosticIssues A` collects 5 `Issue` kinds: `axiomViolation`, `evidenceConflict`, `goalViolated`, `goalUnverified`, and advisory `crossOwnerRead`. Every reported issue satisfies `IssueHolds` (`diagnosticIssues_sound`).
- `archOk A` = `kernelOk A && allGoalsSatisfied A`, proved equivalent to `WellFormed A ∧ Aligned A` (`archOk_eq_true_iff`). Advisory `crossOwnerRead` does not fail `archOk` unless policy enables `requireNoCrossOwnerReads`.
- `gateReport P A` combines validation, `archOk`, and unwaived policy violations:
  ```lean
  theorem gateReport_accepted_iff (P : PolicyProfile) (A : Architecture) :
      (gateReport P A).accepted = true ↔
        architectureValid A = true ∧ archOk A = true ∧ policyViolations P A = []
  ```

### Quantitative Thresholds

A `ScenarioThreshold` attaches `(unit, op ∈ {atLeast, atMost, equal}, target : Nat)` to a scenario. When `requireQuantitativeTargets` is enabled, **every** provenance-valid passing assessment for that scenario must carry a measured `observed` value and matching `observedUnit` that satisfies `op target`—otherwise `quantitativeIssues` reports `missingObservation`, `missingMeasuredValue`, `missingMeasuredUnit`, `unitMismatch`, or `thresholdViolation`.

---

## Trade Studies: Pareto & Interval Utility

A `TradeStudy` compares a finite set of `DesignOption`s (`id`, `satisfies : List Id`) against an architecture's goals, with optional `chosen`, `goalWeights`, `weightedOptions` (score intervals `[low, high]`), and concrete `variants` (`OptionVariant`).

### Boolean Trade-Off Predicates (`Tradeoffs.lean`)

- **Achievable / Infeasible:** a goal is achievable if some option satisfies it; infeasible otherwise (a gap in explored options, not necessarily a logical impossibility).
- **Forced Trade-Off:** goals $g, h$ are each individually achievable, yet no explored option satisfies both (`forcedTradeoff_eq_true_iff`). Critical conflicts are forced trade-offs where both goals have priority `critical`.
- **Strict Pareto Dominance** (`Dominates S b w`): $b$ satisfies every declared goal $w$ does, plus at least one more. Irreflexive and transitive; undeclared goal IDs are ignored by dominance and flagged by `tradeStudyProblems`.
- **Concrete Variants:** when `variants` are attached, the checker derives which goals each variant's evidence actually satisfies and flags any mismatch against the option's claimed `satisfies` list (`variantSatisfactionMismatch`).

### Weighted Interval Dominance (`Weighted.lean`)

With goal weights $w_g \in \mathbb{N}$ and option score intervals $[\ell_{o,g}, u_{o,g}]$:

$$L(o) = \sum_{g \in G} \ell_{o,g} \cdot w_g, \qquad U(o) = \sum_{g \in G} u_{o,g} \cdot w_g$$

Option $b$ **robustly dominates** $w$ (`robustlyDominates`) iff:

$$b \neq w \;\land\; L(b) \ge U(w) \;\land\; U(b) > U(w)$$

Even at $b$'s worst case and $w$'s best case, $b$ ties or beats $w$ and strictly wins at the top. Equal intervals and upper-bound ties never dominate.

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
    title "Weighted Utility Bounds (Bar = Lower, Line = Upper)"
    x-axis ["Option a", "Option b", "Option c"]
    y-axis "Weighted Utility" 0 --> 22
    bar [0, 10, 14]
    line [0, 20, 16]
```

---

## Policy Profiles, Waivers & Baselines

### Cumulative Policy Presets

| Check Family | `--minimal` | `--standard` | `--strict` | `--verified` |
|---|:---:|:---:|:---:|:---:|
| Kernel axioms + structural validation + `archOk` | ✓ | ✓ | ✓ | ✓ |
| Owner principals, accepted ADRs, decision links, module layers/cycles, waiver & retirement hygiene | — | ✓ | ✓ | ✓ |
| Port contracts, no self-connectors, no cross-owner reads | — | — | ✓ | ✓ |
| Deployment domains, replica policies, separation, production AZ coverage | — | — | ✓ | ✓ |
| 1-hop clearances/classifications, approved unexpired gateways, no trust downgrade | — | — | ✓ | ✓ |
| Quantitative thresholds, full metadata coverage, evidence expiry & binding, trade variants | — | — | ✓ | ✓ |
| Transitive multi-hop IFC & declassifiers (`requireInformationFlow`) | — | — | — | ✓ |
| Behavioral protocols & sync deadlock freedom (`requireProtocolSafety`) | — | — | — | ✓ |
| Pure Lean HMAC-SHA256 / envelope attestation (`requireCryptographicAttestation`) | — | — | — | ✓ |

Custom `--policy FILE` loads a partial JSON object overlaid on `PolicyProfile.standard`.

### Time-Bounded Waivers

A `Waiver` suppresses a matching policy violation **only** when:
1. `A.asOf ≤ w.expiresAt` (unexpired at trusted time),
2. `w.rule` is `none` or matches `policyViolationRule v`, and
3. `w.subject ∈ policyViolationSubjects v`.

Suppressed findings are never hidden—they stay visible in `waivedPolicyViolations` and `waivedPolicyViolationCount`. Once `asOf` passes `expiresAt`, the waiver expires, stops suppressing, and triggers `expiredWaiver`.

### Legacy Baselines

Adopting a strict gate on an existing system without fixing every legacy issue on day one:

```bash
architecture-check validate-architecture arch.json --as-of "$NOW" --write-baseline baseline.json
architecture-check validate-architecture arch.json --as-of "$NOW" --baseline baseline.json
```

Baselines store SHA-256 fingerprints of existing validation, policy, and goal findings. Any *new* finding still fails the gate, SARIF suppresses baselined findings automatically, and **kernel violations can never be baselined**.

---

**Previous:** [2. The Model & Kernel Math](02-the-model-and-math.md) · **Next:** [4. Security, Protocols, Evolution & Crypto](04-security-protocols-and-evolution.md)
