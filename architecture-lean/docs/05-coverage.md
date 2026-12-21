# Coverage

The model covers structural, ownership, evidence, policy, and trade-study rules. It does not model runtime behavior, code extraction, or full domain semantics.

| Area | Checked | Not modeled |
|---|---|---|
| Structure | Components, ports, connectors, port direction, port contracts, module layers, dependency cycles | Source import graphs, style-specific rules for vertical slices, plugins, or pipelines |
| Services and deployment | Placements, deployment units, environments, failure domains, replicas, separation, production failure-domain coverage | Network topology, service mesh, serverless lifecycle, protocols, availability probability, orchestration |
| Data | Store ownership, single writer, reads, advisory cross-owner reads, classifications and clearances, thresholds and units | Event schemas, ordering, idempotency, CQRS, sagas, transactions, isolation, consistency, data mesh |
| Ownership and governance | Component, goal, decision, and store ownership; principals; accepted decision records; links; lifecycle; migrations; waivers | Team interaction, cognitive load, Conway alignment, portfolio models, rationale quality, stakeholder coverage |
| Delivery and operations | Gate reports, runtime reconciliation, freshness, versions, digests, placement coverage | SLO arithmetic, probabilistic latency, cost, carbon, CI/CD execution, IaC extraction, telemetry authentication |
| Security | Classification ranks, clearances, trust zones, gateway approver/expiry, trust downgrades | Authentication, authorization, least privilege, threat modeling, transitive data flow |
| Quantitative and trade studies | Integer thresholds, measured values and units; forced trade-offs, conflicts, Pareto dominance, weighted intervals, variants | Probabilities, discounting, continuous utilities, sensitivity analysis, facilitation processes |
| Specialized domains | Reuse of the general model and policy checks | Real-time deadlines, WCET, safety cases, HPC scheduling, ML semantics, consensus, workflow engines, simulation |

Runtime observations are reconciled only when supplied by the caller. Evidence authenticity, artifact-to-model correspondence, and signature verification remain external. See [Soundness and Limits](03-soundness-and-limits.md) and [JSON, CLI, and Policy](06-json-cli-policy.md).
