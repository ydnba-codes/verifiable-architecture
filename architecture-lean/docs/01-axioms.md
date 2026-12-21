# Kernel Axioms

`KernelAxiom` has ten constructors. Each one is a decidable predicate on `Architecture`. There are no Lean `axiom` declarations in the library: `Holds ax A` is `checkAxiom ax A = true`, and `kernelOk` is tied to `WellFormed` by reflection theorems.

## Carrier

`Architecture` is a record of finite lists over `Id = String`. Every field has a default: empty lists, `none`, or `0`.

Core fields:

| Group | Fields |
|---|---|
| Components and interfaces | `components`, `componentOwners`, `ports`, `connectors` |
| Data | `stores`, `storeOwners`, `writes`, `reads` |
| Deployment | `deploymentUnits`, `placements` |
| Goals and verification | `goals`, `goalOwners`, `scenarios`, `fitnessFunctions`, `assessments` |
| Decisions | `decisions`, `decisionOwners` |

`Port` has `id`, `owner`, and `direction` (`provided` or `required`). `Connector` joins a `client` port to a `server` port with `mode` (`sync` or `async`). `Goal` has `id` and `priority` (`critical`, `important`, `optional`). `FitnessFunction` has `id`, `scenario`, and `kind` (`test`, `monitor`, `review`, `proof`, `analysis`). `Assessment` has `scenario`, `verdict` (`pass`, `fail`, `unknown`), `source`, `artifactVersion`, `recordedAt`, and optional fields including `expiresAt`, `observed`, `observedUnit`, `artifactDigest`, `commit`, `issuer`, and `signature`.

Additional layers are default-empty fields:

| Layer | Fields | Checks |
|---|---|---|
| Governance | `principals`, `decisionRecords`, `decisionLinks`, `lifecycle`, `migrations`, `waivers` | Principal ownership, accepted decision records, links, waivers, lifecycle, migrations |
| Modules | `modules`, `moduleDependencies`, `layers`, `moduleLayers` | Layer direction, bounded cycles |
| Contracts | `portContracts` | Name, major, minor compatibility |
| Deployment | `environments`, `environmentUnits`, `failureDomains`, `unitDomains`, `replicaPolicies`, `separationRequirements` | Replicas, separation, environment and failure-domain coverage, production coverage |
| Security | `trustZones`, `componentZones`, `dataClassifications`, `componentClearances`, `zoneGateways` | Clearance ranks, cross-zone gateways, trust downgrades |
| Quantitative | `scenarioThresholds` | Threshold comparisons, units, observations |
| Provenance | `evidenceSources`, `modelVersion`, `asOf`, `componentArtifacts` | Source, version, freshness, binding fields |
| Trade studies | `goalWeights`, `weightedOptions`, `variants` | Weights, intervals, dominance, variant consistency |

Runtime observations are supplied separately as `List RuntimeObservation`. `Architecture/Semantics/Runtime.lean` defines `RuntimeIssue` and `runtimeIssuesFor`.

## The ten axioms

`kernelAxioms` lists the ten constructors. `checkAxiom` interprets each one. `holds_iff_check` records the definitional equality.

| Axiom | Requirement | Not checked by the kernel |
|---|---|---|
| `uniqueIds` | No duplicate within components, ports, connectors, stores, deployment units, goals, scenarios, fitness functions, or decisions | Cross-sort uniqueness; uniqueness in additional layers; ID stability over time |
| `componentOwner` | Every component has exactly one owner entry; every entry names a declared component | Owner is a declared principal; owner competence; availability |
| `interfaceValidity` | Every port belongs to a declared component; every connector's `client` is a declared required port and its `server` is a declared provided port | Distinct endpoint components; contract compatibility; communication behavior; shared-data bypass |
| `dataSovereignty` | Each store has one owner, a declared component; ownership entries name declared stores; every write is by the owner to its declared store; every read names a declared component and store | Forbidding cross-owner reads; runtime access control; physical isolation; transactions |
| `deploymentTotal` | Every component has a placement in a declared unit; placements reference declared components and units | Unit utilization; redundancy; availability; failure-domain separation |
| `goalOwner` | Every goal has exactly one owner entry; every entry names a declared goal | Owner is a declared principal; ownership effectiveness |
| `goalMeasurable` | Every goal has at least one scenario; every scenario names a declared goal | Scenario quality; more than one scenario |
| `verificationGrounded` | Every scenario has a fitness function; fitness functions name declared scenarios; assessments name declared scenarios | Fitness function implementation; evidence truth; provenance and freshness |
| `decisionOwner` | Every decision has exactly one owner entry; every entry names a declared decision | Rationale, alternatives, links; existence of decisions |
| `substantive` | At least one component and at least one goal | Minimum counts above one; decisions; stakeholder coverage; goal value |

## Non-vacuity

Without `substantive`, the empty record would satisfy every universal axiom vacuously, `Aligned` would be vacuously true, and `archOk` would pass. `substantive` rejects it: `Issue.axiomViolation .substantive` is in `diagnosticIssues ({} : Architecture)`, and `archOk ({} : Architecture) = false`.

The kernel is closed-world over the submitted lists. Every reference in those lists is checked, and nothing is quantified over unrepresented elements. IDs are scoped by entity sort.

## Reflection, validation, and policy

```lean
theorem kernelOk_eq_true_iff (A : Architecture) :
    kernelOk A = true ↔ WellFormed A

theorem mem_kernelViolations {A : Architecture} {ax : KernelAxiom} :
    ax ∈ kernelViolations A ↔ ax ∈ kernelAxioms ∧ ¬ Holds ax A

theorem kernelViolations_eq_nil_iff (A : Architecture) :
    kernelViolations A = [] ↔ WellFormed A
```

`architectureValidationProblems A` maps kernel violations to `.kernelAxiom` and adds duplicate references, dangling references, and constraint problems from additional layers. Invalid assessments appear as `.invalidConstraint .invalidProvenance`. `architectureValid A` is true exactly when the list is empty.

`checkArchitecture A` returns a `CheckedArchitecture` proof-carrying wrapper:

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

`kernelOk A = true` does not imply `architectureValid A = true`, because additional layers can have validation problems. Trade studies use `tradeStudyProblems`, `TradeStudyWellFormed`, `CheckedTradeStudy`, and `checkTradeStudy`.

Policy profiles are configuration, not axioms. `gateReport P A` accepts exactly when validation and `archOk` pass and `policyViolations P A` is empty (`gateReport_accepted_iff`). `PolicyProfile.strict` does not change `Holds` or `WellFormed`.

See [Consistency and Independence](02-consistency-and-independence.md), [Soundness and Limits](03-soundness-and-limits.md), [Evidence and Trade-offs](04-evidence-and-tradeoffs.md), and [JSON, CLI, and Policy](06-json-cli-policy.md).
