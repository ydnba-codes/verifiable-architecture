# 6. Soundness, API Reference & Extending the Library

One place for what is proved vs. tested vs. out of scope, the full Lean module and theorem map, and the exact checklist for extending the library without breaking proofs or JSON contracts.

---

## 1. Proof Boundary & Trusted Computing Base

```mermaid
flowchart TB
    subgraph Kernel["Proved Inside Lean 4 Kernel (634 theorems, 0 sorry)"]
        K1["10 Kernel Axioms + Consistency & Mutual Independence"]
        K2["All 16 Semantic Domains <-> Independent Declarative Specs"]
        K3["Unbounded Graph Completeness (Modules, IFC, Sync Cycles)"]
        K4["Meta-Theorems: Write Sovereignty (Refinement & Conformance),\nSafe Migrations, Composed Gate & Reconciliation Acceptance"]
    end

    subgraph Boundary["Tested at the Boundary (479 CLI/schema assertions)"]
        B1["Strict JSON Key Validation & Default Merging (IO/Json.lean)"]
        B2["NIST SHA-256 & RFC 4231 HMAC-SHA256 Vectors + >100 KB Cross-Check"]
        B3["CLI Envelopes, SARIF 2.1.0, JUnit, Baselines, Exit Codes (CheckMain.lean)"]
        B4["Python Extractors, CEGIS Synthesizer & GitHub Action (tools/, dist/)"]
    end

    subgraph Outside["Outside the Guarantee"]
        O1["Code Generation & Formal Verification of Implementation Code"]
        O2["Asymmetric Signatures (Ed25519 / Sigstore / Cosign)"]
        O3["Honesty of External Telemetry Collectors & CI Runners"]
        O4["Dynamic Program Behavior, Distributed Consensus, Probabilistic SLOs"]
    end

    Kernel --> Boundary --> Outside
```

### Code Generation & Implementation Code (Explicit Limit)

This library **does not generate code or infrastructure manifests**—any hardcoded generator would assume a narrow stack (e.g., TypeScript/Rust/Kubernetes) that fails most real repositories. More importantly, **passing the architecture gate does not prove that your implementation code is verified or bug-free.**

- **Recommended mitigation:** use the `verifiable-architecture` agent skill *while developing your code* so the agent continuously aligns new modules, interfaces, data access, and deployments with the verified architecture model (paired with `check-conformance`, `check-migration`, and `reconcile-architecture`).
- **No verification guarantee on written code:** keeping code aligned with a verified architecture reduces structural drift, but formally verifying arbitrary application code against an architectural specification is a far broader research problem than this repository addresses.

### Honest Coverage Matrix

| Domain | Checked by `architecture-check` | Explicitly Out of Scope |
|---|---|---|
| **Structure & code** | Ports, connectors, contracts (`name`, `major`, `minor`), module layers, arbitrary-length dependency cycles, extracted conformance | Full type/payload schema checking, dynamic reflection/DI graphs |
| **Data & security** | Single-writer ownership, cross-owner reads, 1-hop clearances, approved unexpired gateways, trust monotonicity, multi-hop DIFC & declassifiers | AuthN/AuthZ rules, encryption at rest/transit, SQL transactions/isolation levels |
| **Protocols & deployment** | `atLeastOnce` async idempotency, reverse saga compensators, sync call deadlock cycles, AZ/domain replica spread, separation, production coverage | Service-mesh routing, autoscaling, Raft/Paxos consensus, tail latency queueing |
| **Evidence & crypto** | Source/version/freshness provenance, thresholds, strict binding metadata, pure Lean HMAC-SHA256 & SHA-256 envelope signatures | Asymmetric Ed25519/Sigstore verification, proving a collector didn't lie |
| **Evolution & trade-offs** | Lifecycle, waivers, migrations, compositional refinement, expand-contract rollout safety, Pareto & interval robust dominance | Continuous utility curves, sensitivity analysis, organizational cognitive load |

---

## 2. Repository Architecture & API Map

```mermaid
flowchart TD
    K["Kernel/\nSyntax (47 fields) · Axioms (10)\nWitness · Consistency · Independence"]
    S["Semantics/ (19 modules)\nEvidence · Diagnostics · Validation · Modules\nContracts · Deployment · Security · Quantitative\nGovernance · Runtime · Tradeoffs · Weighted\nTradeReport · InformationFlow · Protocols\nRefinement · Conformance · Attestation · Policy"]
    Sp["Specs/ (17 modules)\nCommon + Independent Prop Specs &\nReflection / Completeness Proofs"]
    IO["IO/\nJson.lean · Sha256.lean"]
    CLI["CheckMain.lean -> architecture-check"]
    Tools["tools/\nextractors/ & synthesizer/"]

    K --> S --> Sp
    S --> IO --> CLI
    Tools <--> CLI
```

Import the root module `Architecture` (`open Architecture`) to access everything below:

| Module | Key Definitions & Theorems |
|---|---|
| `Kernel.Syntax` | `Id`, `Architecture` (47 defaulted fields), `Declassifier`, `DeliveryGuarantee`, `ConnectorProtocol`, `Attester`, `RuntimeObservation` |
| `Kernel.Axioms` | `KernelAxiom`, `checkAxiom`, `Holds`, `WellFormed`, `kernelOk`, `kernelViolations`, `kernelOk_eq_true_iff`, `mem_kernelViolations` |
| `Kernel.Witness` / `Consistency` / `Independence` | `baseArchitecture`, `kernel_consistent`, `Independent`, `kernel_independent`, `removing_any_axiom_enlarges_models` |
| `Semantics.Evidence` + `Specs.Evidence` | `assessmentProvenanceValid`, `invalidAssessments`, `goalStatus`, `allGoalsSatisfied`, `Aligned`, `assessmentProvenanceValid_eq_true_iff`, `allGoalsSatisfied_iff` |
| `Semantics.Diagnostics` | `Issue`, `diagnosticIssues`, `archOk`, `diagnosticIssues_sound`, `archOk_eq_true_iff` |
| `Semantics.Validation` + `Specs.Validation` | `ValidationProblem`, `CheckedArchitecture`, `checkArchitecture`, `TradeStudyProblem`, `CheckedTradeStudy`, `architectureValid_eq_true_iff_spec`, `tradeStudyWellFormed_eq_true_iff_spec` |
| `Semantics.Modules` + `Specs.Modules` | `layerViolations`, `cyclicModules`, `modulePolicyOk`, `hasDependencyCycleFrom_iff_cycle`, `modulePolicyOk_eq_true_iff_of_declared` |
| `Semantics.Contracts` + `Specs.Contracts` | `contractsCompatible`, `missingContractConnectors`, `incompatibleContractConnectors`, `contractsOk_eq_true_iff` |
| `Semantics.Deployment` + `Specs.Deployment` | `replicaDeficits`, `separationViolations`, `unitsMissingEnvironment`, `unitsMissingFailureDomain`, `productionEnvironmentIssues`, `deploymentPolicyOk_eq_true_iff` |
| `Semantics.Security` + `Specs.Security` | `dataAccessViolations`, `gatewayApproved`, `connectorTrustDowngrade`, `unauthorizedCrossZoneConnectors`, `securityPolicyOk_eq_true_iff` |
| `Semantics.InformationFlow` + `Specs.InformationFlow` | `TransitiveFlowViolation`, `declassifierBlocksRank`, `transitiveFlowViolations`, `ifcPolicyOk`, `ifcPolicyOk_eq_true_iff_nonInterference` |
| `Semantics.Protocols` + `Specs.Protocols` | `ProtocolViolation`, `syncDeadlockComponents`, `protocolViolations`, `protocolsOk`, `hasSyncCycleFrom_iff_cycle`, `protocolsOk_eq_true_iff_of_declared` |
| `Semantics.Refinement` + `Specs.Refinement` | `RefinementMap`, `refinementIssues`, `refines`, `refines_preserves_write_sovereignty`, `safeMigrationStep`, `safeMigrationPlan`, `safeMigrationPlan_all_wellFormed` |
| `Semantics.Conformance` + `Specs.Conformance` | `ConformanceIssue`, `conformanceIssues`, `conforms`, `conformanceReport`, `conforms_eq_true_iff`, `conforms_preserves_write_sovereignty` |
| `Semantics.Attestation` + `Specs.Attestation` | `hmacSha256Hex`, `hmacSha256VectorsOk`, `canonicalAssessmentPayload`, `signAssessmentHmac`, `assessmentSignatureValid`, `attestationsOk_eq_true_iff` |
| `Semantics.Quantitative` + `Specs.Quantitative` | `ThresholdIssue`, `quantitativeIssues`, `quantitativeOk_eq_true_iff` |
| `Semantics.Governance` + `Specs.Governance` | `ownerPrincipalViolations`, `missingDecisionRecords`, `expiredWaivers`, `retiredComponentsInUse`, `incompleteMigrations`, `governancePolicyOk_eq_true_iff` |
| `Semantics.Tradeoffs` / `Weighted` / `TradeReport` + `Specs.Weighted` | `TradeStudy`, `dominates_eq_true_iff`, `forcedTradeoff_eq_true_iff`, `utilityLower`, `utilityUpper`, `robustlyDominates_eq_true_iff`, `weightedFrontier`, `analyzeTradeStudy` |
| `Semantics.Runtime` + `Specs.Runtime` | `RuntimeIssue`, `runtimeIssuesFor`, `runtimeReconciliationReportWith`, `mem_runtimeIssuesFor_iff`, `runtimeReconciliationReportWith_clean_eq_true_iff` |
| `Semantics.Policy` + `Specs.Policy` | `PolicyProfile` (`minimal`/`standard`/`strict`/`verified`), `PolicyViolation`, `waiverApplies`, `gateReport`, `gateReport_accepted_iff_spec`, `tradeStudyGateReport_accepted_iff_spec` |
| `IO.Json` & `IO.Sha256` | Strict parsers (`parse*JsonWith`), encoders (`encode*`), `sha256Hex`, `sha256HexOfArray`, `sha256K_size`, `sha256VectorsOk` |

---

## 3. Extending the Library Safely

A change is not done when Lean compiles—it is done when the carrier, semantics, specs, JSON codecs, schemas, CLI, tests, and docs all agree.

### Where Does Your Change Belong?

```mermaid
flowchart TD
    Q{"What kind of rule are you adding?"}
    Q -->|"Universal structural invariant\n(every model ever)"| KA["Kernel/Axioms.lean\n(expensive: needs new consistency\n& independence witnesses)"]
    Q -->|"New entity or metadata"| Syn["Kernel/Syntax.lean (defaulted field)\n-> Validation -> Semantics -> Specs\n-> IO/Json -> schema/"]
    Q -->|"Opt-in team / compliance rule"| Pol["Semantics/Policy.lean + Specs/Policy.lean\n(flag + PolicyViolation + rule/subjects\n+ RawPolicyViolationSpec)"]
    Q -->|"New extractor or solver heuristic"| Tool["tools/extractors/ or tools/synthesizer/"]
```

### Checklist Before Opening a PR

1. **Zero proof shortcuts:** never use `axiom`, `sorry`, `admit`, `native_decide`, `partial`, or `unsafe`.
2. **Default every new `Architecture` field** (`:= []`, `:= none`, or `:= 0`) so existing witnesses stay valid.
3. **Import every new module** from `Architecture.lean` (`check_extension.py` enforces 100% reachability).
4. **Update all JSON boundaries together:** `IO/Json.lean` strict key validator + optional-field defaults, closed JSON Schema (`additionalProperties: false`), `CheckMain.lean` (`explainCode` + SARIF rule), and `scripts/check_schemas.py` tests.
5. **Audit new theorems:** add `#print axioms` entries in `scripts/AxiomAudit.lean`.
6. **Run the full gate & sign your commit (`git commit -s`):**

```bash
export PATH="$HOME/.elan/bin:$PATH"
(cd architecture-lean && ./scripts/verify.sh)
node .github/scripts/test_action.cjs
python3 tools/extractors/test_extractors.py
python3 tools/synthesizer/test_synthesizer.py
```

| Verification Script | Enforces |
|---|---|
| `scripts/check_forbidden.py` | Comment/string-aware ban on `axiom`, `sorry`, `sorryAx`, `admit`, `native_decide`, `ofReduceBool` |
| `scripts/check_extension.py` | Defaulted fields, kernel axiom parity, 10 independence theorems, 100% module reachability, schema-to-struct parity |
| `scripts/check_doc_links.py` | Zero broken relative Markdown links across the repository |
| `scripts/AxiomAudit.lean` | Every audited theorem depends only on `{propext, Classical.choice, Quot.sound}` |
| `scripts/check_schemas.py` | Schema, CLI, SARIF, JUnit, waiver, baseline, `--verified`, conformance, refinement, migration & SHA-256 contract assertions |

---

**Previous:** [5. Extractors, Conformance & Synthesizer](05-extractors-conformance-and-synthesizer.md) · **Start over:** [1. Getting Started](01-getting-started.md)
