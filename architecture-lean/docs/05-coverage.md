# Coverage

Software architecture covers more ground than one model can hold. This checker focuses on the parts that can be stated as finite relationships and decided by a program. That makes some areas a natural fit and leaves others to people, tests, and specialized tools.

## Structure and code organization

The model understands components, ports, connectors, port contracts, modules, layers, module assignments, and module dependencies. It can check that connectors join ports in the right direction, that layer dependencies point downward, and that the declared module graph has no cycles.

It does not read source code or import graphs. It does not know whether a module really implements a vertical slice, a plugin boundary, or a clean-architecture ring. Those patterns need an extractor or a manual model. The contract check compares names and version numbers, not payload schemas or protocol behavior.

## Services and deployment

Components, synchronous and asynchronous connectors, deployment units, placements, environments, environment units, failure domains, unit-domain assignments, replica policies, and separation requirements all have checks. You can ask whether every component is placed, whether a replica policy spans enough failure domains, whether two components that must be separated share a unit or a domain, and whether every production environment has a unit with a failure domain.

The model does not represent service-mesh routing, regional cloud topology, serverless lifecycle, autoscaling, or orchestration behavior. It can record that a component is placed in a unit, but it cannot prove that the running cluster matches that placement. Runtime reconciliation can compare a supplied observation file with the declared placements, versions, digests, and environment labels, but the observations remain caller input.

## Data and integration

The data layer records stores, store owners, writes, and reads. It requires each store to have one owner and one writer, and it can report reads made by components other than the owner. Security metadata can attach data classifications to stores and clearances to components, and the checker can report direct accesses where the clearance rank is lower than the classification rank.

The model does not understand event schemas, topic ordering, delivery guarantees, idempotency enforcement at the broker, CQRS projections, saga compensation at runtime, transactions, isolation levels, consistency models, or data-mesh ownership rules. The `Protocols` layer does give the `sync`/`async` labels checkable semantics (idempotency for at-least-once async consumers, reverse-direction compensators, and synchronous call-graph cycles), but that is a check over the declared contract, not over a running broker.

## Ownership and governance

Components, goals, decisions, and stores have ownership entries. Principals can be declared as teams, roles, people, or external parties, and policy can require every component, goal, and decision owner to resolve to a declared principal. Decision records carry a status and rationale, decision links tie a decision to an element, and policy requires accepted decision records for declared decisions.

Lifecycle records track whether a component is experimental, active, deprecated, or retired. Migrations track planned, in-progress, complete, or rolled-back moves between components. Waivers carry a subject, owner, reason, expiry, and optional rule. Policy can reject retired components that are still placed, deprecated components without replacements, incomplete migrations, and expired waivers. Real waivers can suppress matching policy violations until their expiry.

The model does not try to represent team interaction modes, cognitive load, Conway alignment, portfolio management, rationale quality, or stakeholder coverage. Those are governance questions that need more than a finite predicate.

## Delivery and operations

The checker produces deterministic gate reports, can emit pretty text, SARIF, or JUnit, and can reconcile runtime observations. Observations can carry component, unit, artifact version, environment, collection time, source, and digest. Reconciliation checks placement coverage, expected component versions and digests, environment labels, duplicates, conflicts, missing sources, missing timestamps, future timestamps, and staleness.

It does not compute SLOs, error budgets, probabilistic latency, availability percentages, cost, or carbon. It does not authenticate telemetry or prove that a collector is honest.

## Security

Security metadata includes trust zones, component-zone assignments, store classifications, component clearances, and zone gateways. A cross-zone connector needs an approved gateway with a declared principal approver and an expiry no earlier than the verification time. A connector that moves from a higher-trust zone to a lower-trust zone is rejected even if a boolean approval exists.

This is a structural check over declared zones and classifications. It is not authentication, authorization, least-privilege enforcement, threat modeling, or encryption verification. The direct declared read/write checks are joined by the transitive information-flow layer described below, which reaches across connector hops and declassifiers; it is still reasoning over the declared model, not over real network traffic.

## Transitive information flow and declassifiers

The `InformationFlow` layer gives the checker what the zone model alone could not: an indirect-flow analysis. Starting from a component's clearance rank, the checker expands a bounded frontier across connector hops, and a connector crossing a rank boundary is only permitted when a declared declassifier applies to it. `declassifierBlocksRank` decides whether a declassifier justifies the downgrade, and it has an expiry, so an expired declassifier stops unblocking flows. `transitiveFlowViolations` reports stores reachable by transitive readers with too-low clearance, and `ifcPolicyOk` is the pass/fail entry point. The `Architecture.Specs.InformationFlow` module proves the executable frontier walk equivalent to a declarative reachability specification (`FlowReachesIn`, `FlowWalk`), including a bounded-search completeness theorem for declared models, and `ifcPolicyOk_eq_true_iff_nonInterference` connects a passing gate to a non-interference property.

The guarantee is still over the declared graph. It does not observe real data movement, and a declassifier is trusted input: the model checks that it exists, applies, and has not expired, not that the classification change was justified by an external review.

## Behavioral protocols and sync deadlock freedom

The `Protocols` layer gives `sync` and `async` connector labels actual semantics. For `async` at-least-once connectors it requires the consumer contract to be idempotent. For sagas it checks that every compensation connector reverses the endpoints of the flow it compensates, so a compensator pointing at the wrong component is a finding. For synchronous calls it builds the call graph (`syncCallTargets`, `expandSync`, `syncReachableWithin`) and reports every component on a synchronous call cycle with `syncDeadlockComponents`, since a cycle of blocking calls is a deadlock. `protocolsOk` is the pass/fail entry point, and `Architecture.Specs.Protocols` proves it against declarative reachability and cycle specifications, again with bounded-search completeness.

What stays outside: the model checks the declared interaction contract, not middleware behavior. Delivery guarantees in a real broker, retry storms, timeouts, and partial failure are outside the predicate; the checks say whether the declared protocol shape is safe, not whether a deployed message bus honors it.

## Compositional refinement and migration safety

The `Refinement` layer checks that a concrete architecture is a faithful refinement of an abstract one: every abstract component maps (`RefinementMap`, `IdMapping`), stores keep their sovereign owner, writes still respect the abstract write rules, and placements refine the abstract units. `refines` is the boolean verdict and `refinementIssues` the itemized list. On top of it, `safeMigrationStepIssues` checks that one expand-contract migration step never removes a port that the successor still requires, never breaks a port contract without a compatible bump, and never leaves a store's owner unmigrated; `safeMigrationPlan` chains such steps. `Architecture.Specs.Refinement` proves both directions, including `refines_preserves_write_sovereignty`.

This checks the declared evolution path, not the deployed reality. A migration declared safe can still be executed badly; the model cannot see rollback scripts or database state.

## Pure Lean HMAC-SHA256 attestation

The `Attestation` layer verifies evidence signatures in pure Lean. `Architecture.Semantics.Attestation` implements HMAC-SHA256 over a canonical assessment payload (`canonicalAssessmentPayload`, `hmacSha256Hex`) and the SHA-256 envelope format, both exercised against the standard test vectors by `hmacSha256VectorsOk` and the SHA-256 vector tests in `Architecture.IO.Sha256`. `attesterFor` resolves a declared attester by issuer, `assessmentSignatureValid` recomputes the signature and compares it, and `attestationsOk` is the gate-level entry point wired into `PolicyProfile.verified`. `Architecture.Specs.Attestation` supplies the lookup, validity, and `attestationsOk_eq_true_iff` specifications.

This is symmetric-key verification over declared attesters with keys supplied at verification time. It is not asymmetric Ed25519 or Sigstore verification (an external verifier is still required for those), and the checker does not prove that the key holder is honest or that the evidence collector is trustworthy.

## Downward compilation, extraction, conformance, and synthesis

`Architecture.Codegen.Emit` is a pure, gate-enforced downward compiler: `emitArtifacts` turns a model into Kubernetes `NetworkPolicy`/`Deployment` manifests, SQL single-writer RBAC DDL, TypeScript and Rust port scaffolds, OpenAPI 3.1 stubs, and fitness-harness specs, and `emitChecked` refuses input that has not passed validation. Theorems such as `emit_all_k8s_network_policies` and `emit_all_sql_store_sovereignty` prove that emitted artifacts carry the security-relevant annotations. The CLI `emit` command refuses to write when the selected policy gate rejects the model.

Outside Lean, `tools/extractors/` are deterministic, zero-dependency Python tools that extract code, SQL, Kubernetes, and OpenAPI facts into architecture JSON, which `check-conformance` then compares against a spec (`Architecture.Semantics.Conformance.conforms`, `conformanceReport`, with conformance-drift theorems). `tools/synthesizer/synthesize.py` synthesizes placements and gateways with a Pareto frontier and a CEGIS loop that repairs constraint violations until `architecture-check` accepts the result. The extractors are honest parsing, not verified compilation: their output is checked, not trusted, and the synthesizer's candidate is verified by the gate, not proven optimal. The checker itself still does not read source code or IaC directly.

## Quantitative checks and trade studies

Scenario thresholds compare integer targets with recorded observed values and units. Every provenance-valid passing assessment must carry a value and a matching unit. The strict profile requires a threshold for every scenario.

Trade studies work over a finite set of options and the declared goals. They compute achievability, compatibility, forced trade-offs, critical conflicts, Pareto dominance, sacrificed goals, variant consistency, and weighted interval dominance. Weighted analysis uses natural-number intervals and treats missing values as zero. It does not handle probabilities, discount rates, continuous utility functions, or sensitivity analysis.

## Specialized domains

The general model can be reused in specialized settings by encoding domain facts as components, stores, goals, scenarios, decisions, and identifiers. That does not give you domain semantics for free. Real-time deadlines, worst-case execution time, safety cases, HPC scheduling, machine-learning evaluation, consensus protocols, workflow engines, and simulations each need their own predicates.

## The boundary in one sentence

The checker works over a finite architecture description and the evidence you attach to it. It can check structural rules, transitive information flow and declassifiers, protocol shape and synchronous deadlock cycles, refinement and migration safety, HMAC-SHA256 and SHA-256-envelope attestation against declared attesters, and configurable policy, recorded evidence consistency, trade-study relationships, and supplied runtime observations. It can compile a gate-accepted model downward into checked artifacts, and it can conformance-check facts extracted by the external tools. It does not authenticate telemetry, verify asymmetric signatures, or read source code itself. Everything outside that description remains outside the guarantee. Deep dives: [Mathematical Foundations](09-mathematical-foundations.md), [Information Flow, Protocols, and Evolution](10-information-flow-protocols-and-evolution.md), [Cryptography, Codegen, and Conformance](11-cryptography-codegen-and-conformance.md), and [Synthesizer and Architecture Walkthrough](12-synthesizer-and-architecture-walkthrough.md).
