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

The model does not understand event schemas, topic ordering, delivery guarantees, idempotency, CQRS projections, saga compensation, transactions, isolation levels, consistency models, or data-mesh ownership rules. A `sync` or `async` connector label tells you the intended interaction style, not the protocol semantics.

## Ownership and governance

Components, goals, decisions, and stores have ownership entries. Principals can be declared as teams, roles, people, or external parties, and policy can require every component, goal, and decision owner to resolve to a declared principal. Decision records carry a status and rationale, decision links tie a decision to an element, and policy requires accepted decision records for declared decisions.

Lifecycle records track whether a component is experimental, active, deprecated, or retired. Migrations track planned, in-progress, complete, or rolled-back moves between components. Waivers carry a subject, owner, reason, expiry, and optional rule. Policy can reject retired components that are still placed, deprecated components without replacements, incomplete migrations, and expired waivers. Real waivers can suppress matching policy violations until their expiry.

The model does not try to represent team interaction modes, cognitive load, Conway alignment, portfolio management, rationale quality, or stakeholder coverage. Those are governance questions that need more than a finite predicate.

## Delivery and operations

The checker produces deterministic gate reports, can emit pretty text, SARIF, or JUnit, and can reconcile runtime observations. Observations can carry component, unit, artifact version, environment, collection time, source, and digest. Reconciliation checks placement coverage, expected component versions and digests, environment labels, duplicates, conflicts, missing sources, missing timestamps, future timestamps, and staleness.

It does not compute SLOs, error budgets, probabilistic latency, availability percentages, cost, or carbon. It does not authenticate telemetry or prove that a collector is honest.

## Security

Security metadata includes trust zones, component-zone assignments, store classifications, component clearances, and zone gateways. A cross-zone connector needs an approved gateway with a declared principal approver and an expiry no earlier than the verification time. A connector that moves from a higher-trust zone to a lower-trust zone is rejected even if a boolean approval exists.

This is a structural check over declared zones and classifications. It is not authentication, authorization, least-privilege enforcement, threat modeling, encryption verification, or transitive data-flow analysis. A direct declared read or write can be checked; an indirect flow through another component needs a richer model.

## Quantitative checks and trade studies

Scenario thresholds compare integer targets with recorded observed values and units. Every provenance-valid passing assessment must carry a value and a matching unit. The strict profile requires a threshold for every scenario.

Trade studies work over a finite set of options and the declared goals. They compute achievability, compatibility, forced trade-offs, critical conflicts, Pareto dominance, sacrificed goals, variant consistency, and weighted interval dominance. Weighted analysis uses natural-number intervals and treats missing values as zero. It does not handle probabilities, discount rates, continuous utility functions, or sensitivity analysis.

## Specialized domains

The general model can be reused in specialized settings by encoding domain facts as components, stores, goals, scenarios, decisions, and identifiers. That does not give you domain semantics for free. Real-time deadlines, worst-case execution time, safety cases, HPC scheduling, machine-learning evaluation, consensus protocols, workflow engines, and simulations each need their own predicates.

## The boundary in one sentence

The checker works over a finite architecture description and the evidence you attach to it. It can check structural rules, configurable policy, recorded evidence consistency, trade-study relationships, and supplied runtime observations. Everything outside that description remains outside the guarantee.
