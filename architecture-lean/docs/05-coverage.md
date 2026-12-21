# Coverage of Architecture Practice

Architecture practice is commonly organized into seven school families across
six axes. This library does not prescribe a school; it provides a finite, decidable model
and checks for structural, ownership, evidence, trade-off, and policy claims
that those schools rely on. Coverage has three levels:

- **Directly checked:** computed by kernel, validation, diagnostics, or policy
  predicates; reflection results and the example-backed boundary are in
  [Soundness and Limits](03-soundness-and-limits.md).
- **Modeled as data:** represented in `Architecture` or `TradeStudy` fields and
  available to checks, without a full semantics of the underlying phenomenon.
- **External or runtime policy:** depends on trusted measurements, human
  review, external attestation verification, or a deployed system outside the
  finite model.

## Enforcement boundary

The kernel directly enforces structural well-formedness and traceability:
unique identifiers, single ownership, direction-correct interfaces, single
store writer, deployment totality, owned goals, goal-to-scenario-to-fitness
grounding, owned decisions, and non-vacuity (see [The Kernel Axioms](01-axioms.md)).
The evidence and trade-study layers add provenance-valid assessment status,
diagnostics, and declarative trade analysis (see
[Evidence and Trade-offs](04-evidence-and-tradeoffs.md)). Validation adds
duplicate, dangling-reference, and constraint checks; policy profiles add
configurable checks for modules, contracts, deployment domains, security
classifications, thresholds, governance records, variants, and coverage. These
layers remain configuration over the finite model, not new kernel axioms (see
[JSON, CLI, and Policy Profiles](06-json-cli-policy.md)). Runtime observations
are reconciled against the declared model only when supplied by the caller.

## Seven school families

| Family | Directly checked | Modeled as data | Gaps and external policy |
|---|---|---|---|
| **1. Structure and code organization** (layered, hexagonal, onion, clean, vertical slice, microkernel, pipeline/filter, blackboard, component/UI) | Component/port/connector structure (`interfaceValidity`); module layer direction (`layerViolations`) and bounded cycles (`cyclicModules`, `modulePolicyOk`); port contract compatibility (`contractsCompatible`, `contractsOk`); policy flags `requireModulePolicy`, `requireConnectorContracts`, `forbidSelfConnectors`, `requireModuleCoverage` | `modules`, `moduleDependencies`, `layers`, `moduleLayers`, `portContracts`, components, ports, connectors | No source or import-graph extraction; no style-specific checks for vertical slices, plugins, pipelines, blackboards, or UI patterns; contracts compare name, major, and minor only |
| **2. Services and deployment topologies** (monolith, modular monolith, SOA, microservices, service-based, SCS, serverless, space-based, actor/reactive, P2P, cloud-native/edge/fog, client-server, web-queue-worker) | Components, `sync`/`async` connectors, placements (`deploymentTotal`), single store owner/writer (`dataSovereignty`); deployment replica, separation, environment, and failure-domain checks (`replicaDeficits`, `separationViolations`, `unitsMissingEnvironment`, `unitsMissingFailureDomain`, `deploymentPolicyOk`); `requireDeploymentDomains` | `environments`, `environmentUnits`, `failureDomains`, `unitDomains`, `replicaPolicies`, `separationRequirements`; runtime observations passed to `runtimeIssuesFor` | No network/service-mesh topology, serverless lifecycle, actor mailbox, P2P protocol, or edge/fog latency semantics; no probabilistic availability or real scaling behavior; runtime orchestration is external |
| **3. Data, integration, and interaction** (event-driven, event sourcing/CQRS, API styles, orchestration/choreography/sagas, data architecture/mesh/pipelines, micro-frontends, local-first/offline) | Store ownership, direct writes, reads (`dataSovereignty`); advisory `crossOwnerRead`; connector direction (`interfaceValidity`); `contractsCompatible`; integer threshold checks (`quantitativeIssues`); data-access classification and clearance (`dataAccessViolations`) | `CommMode`, `stores`, `storeOwners`, `writes`, `reads`, `portContracts`, `scenarioThresholds`, `dataClassifications`, `componentClearances`, decision links to stores | No event schemas, delivery guarantees, stream ordering, idempotency, CQRS projections, saga compensation, transactions/isolation/consistency models, data-mesh governance, pipeline semantics, or offline sync |
| **4. Sociotechnical and enterprise** (DDD, Team Topologies/Conway, enterprise architecture, evolutionary/agile, formal methods/MDA) | Exact ownership for components, goals, decisions, and stores; non-vacuity (`substantive`); goal-to-scenario-to-fitness-to-assessment traceability (`goalOwner`, `goalMeasurable`, `verificationGrounded`); provenance/freshness; principals (`ownerPrincipalViolations`, `requireOwnerPrincipals`); decision records/links; lifecycle, migration, and waiver hygiene (`governancePolicyOk`, `expiredWaivers`, `retiredComponentsInUse`, `deprecatedWithoutReplacement`, `incompleteMigrations`) | `principals`, `decisionRecords`, `decisionLinks`, `lifecycle`, `migrations`, `waivers`, ownership IDs, goals, scenarios, fitness functions, assessments | No team interaction modes, cognitive load, Conway alignment analysis, enterprise capability/portfolio model, rationale or alternatives quality, or stakeholder coverage; governance decisions are external |
| **5. Delivery and operating schools** (DevOps, SRE, platform engineering, security architecture, resilience/observability, FinOps/green) | Validation and checked inputs (`architectureValid`, `checkArchitecture`, `checkTradeStudy`); diagnostics; evidence conflict and goal status; gate acceptance (`gateReport`, `tradeStudyGateReport`) under `PolicyProfile`; deployment/security/threshold checks; runtime reconciliation (`runtimeIssuesFor`, `runtimeReconciliationReportWith`); fitness kind labels | `FitnessFunction.kind`, `Assessment` verdict/provenance/`observed`, `Environment`, `ScenarioThreshold`, `Waiver`, `LifecycleRecord` | No SLO/error-budget arithmetic, probabilistic latency/availability, cost or carbon accounting, CI/CD, IaC, container/orchestration, supply-chain attestation, telemetry authentication, full authentication/authorization, zero-trust enforcement, or threat modeling; evidence truth is trusted input |
| **6. Specialized domains** (real-time/embedded/IoT, safety-critical/assurance, HPC/big compute, ML/AI, blockchain/Web3, workflow/BPM/rule-based, game/simulation) | General kernel, validation, provenance, and policy checks; integer threshold comparisons; failure-domain and separation checks; decision and ownership accountability | Domain entities must be encoded as components, stores, goals, scenarios, decisions, or IDs; `modelVersion`/`artifactVersion` record model provenance only | No real-time deadlines, WCET, timing, hazard/fault-tree/safety-case semantics, HPC performance or scheduling models, ML dataset/training/evaluation semantics, blockchain consensus/finality, workflow/BPM/rule-engine semantics, or game/simulation loops |
| **7. Traditions and influences** (SEI quality-attribute tradition, components-and-connectors tradition, pattern and product-line tradition) | SEI-style goals, priorities, scenarios, fitness functions, assessments, and trade studies (`forcedTradeoff`, `criticalConflictPairs`, `dominates`, `TradeReport`, weighted intervals); components-and-connectors carrier and kernel; decision ownership; option variants | `Goal.priority`, `TradeStudy.goalWeights`, `weightedOptions`, `variants` (`OptionVariant`), `DecisionRecord`, `DecisionLink`; reusable Lean definitions | No ATAM/SAAM facilitation or voting process, pattern catalog, feature-model semantics, code generation, or artifact-to-model trace; weighted utility is integer interval arithmetic without probability or discounting |

## Six axes

| Axis | Where covered | Main boundary |
|---|---|---|
| 1. Structure and code organization | Family 1: kernel interfaces, modules/layers, port contracts | Declared module graph only; no code extraction or internal style verification |
| 2. Services and deployment topology | Family 2: components, connectors, placements, deployment domains, replicas, separation | No runtime topology, protocol, availability probability, or orchestration behavior |
| 3. Data, integration, and interaction | Family 3: store sovereignty, reads/writes, connector mode, contracts, classifications, thresholds | No event/transaction/consistency/workflow semantics; integration runtime is external |
| 4. Sociotechnical and enterprise | Family 4: ownership, principals, decisions, lifecycle, migrations, waivers, traceability | No team topology, cognitive load, enterprise portfolio, or rationale quality analysis |
| 5. Delivery, operations, and assurance | Family 5 and shared gates/evidence: policy profiles, validation, diagnostics, runtime reconciliation | No probabilistic SLOs, FinOps/green accounting, CI/CD/IaC/supply chain, full authN/authZ, or telemetry trust |
| 6. Domain constraints | Family 6: reusable structural/evidence/threshold checks encoded per domain | No timing, safety, ML, workflow, blockchain, or simulation semantics |

The seventh family, **traditions and influences**, is cross-cutting lineage
rather than a seventh axis: components-and-connectors feeds the carrier,
quality-attribute scenarios feed goals and evidence, and pattern/product-line
thinking appears in explicit trade studies, option variants, and decision
records.

## Key non-goals

- No full authentication, authorization, least-privilege enforcement, or threat
  model; security checks compare declared classification ranks, gateway approver/expiry metadata,
  trust-level downgrades, and cross-zone approvals.
- No workflow/BPM/rule-engine semantics, event schema or protocol semantics,
  transaction isolation, or distributed consistency models.
- No probabilistic SLOs, latency/availability distributions, cost or carbon
  models, or numeric simulation; thresholds compare declared integer targets
  against recorded `observed` values, and weighted utility uses `Nat` intervals.
- No extraction or trace from source code, import graphs, IaC, deployment
  artifacts, or telemetry; `runtimeIssuesFor` checks caller-supplied observations, placement coverage, provenance, and freshness.
- No team cognitive-load or communication-structure model, enterprise
  capability model, or decision-rationale quality analysis.
- No verified JSON parser, schema correspondence, or general round-trip theorem;
  strict validators, closed schemas, independent schema checks, and CLI contract
  tests cover that boundary.
- No deductive completeness or proof of runtime truth; the contract is the
  finite decidable fragment over the submitted model and evidence.

See [The Kernel Axioms](01-axioms.md),
[Consistency and Independence](02-consistency-and-independence.md),
[Soundness and Limits](03-soundness-and-limits.md),
[Evidence and Trade-offs](04-evidence-and-tradeoffs.md),
[JSON, CLI, and Policy Profiles](06-json-cli-policy.md), and
[API Reference](07-api-reference.md) for the corresponding definitions and
theorems.
