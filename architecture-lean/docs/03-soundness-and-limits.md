# Soundness and Limits

A proof is only useful if you know what it covers. This page separates three things: statements the Lean library actually proves, checks the library computes and tests, and questions that stay outside the model.

The short version is that the kernel, diagnostics, evidence filtering, trade predicates, validation entry points, verification layers, and gate acceptance have machine-checked guarantees. Independent specification modules cover evidence provenance, contracts, quantitative checks, governance, deployment, security, transitive information flow, protocols, refinement and migrations, conformance, attestation, weighted analysis, runtime reconciliation, module policy, structural validation, trade-study validation, policy violations, waivers, and report acceptance, each with reflection theorems connecting the executable function to a declarative predicate. Most model and runtime inputs are supplied by the caller, so the checker can validate their shape and consistency, not their truth; attestation signatures are checked cryptographically against declared keys.

## What is proved

### The kernel and its checker agree

The kernel is the smallest layer. It defines ten axioms over the core fields of an `Architecture`. `Holds ax A` is literally `checkAxiom ax A = true`, and `WellFormed A` means every axiom in `kernelAxioms` holds. The reflection theorem is:

```lean
theorem kernelOk_eq_true_iff (A : Architecture) :
    kernelOk A = true ↔ WellFormed A
```

There are companion theorems for the violation list. An axiom appears in `kernelViolations A` exactly when it is in `kernelAxioms` and fails on `A`. The list is empty exactly when `A` is well formed. Because the kernel predicates are finite Boolean functions over lists, Lean can prove those statements once and use them for every model.

### Evidence status follows the evidence rules

An assessment passes provenance when three things are true. Its source must be listed in `evidenceSources`. Its `artifactVersion` must equal the model's `modelVersion`. Its recorded time must be no later than `A.asOf`, and if it has an expiry, `A.asOf` must be no later than that expiry. The theorem `mem_invalidAssessments_iff` says an assessment is in `invalidAssessments` exactly when it is declared in `A.assessments` and fails one of those conditions.

Scenario verdicts, conflicts, and goal statuses use only assessments that pass provenance. That filtering is part of the definitions, not a separate UI step. If a passing assessment has an undeclared source, a mismatched version, a future timestamp, or an expiry before the verification time, it does not make a goal satisfied.

The diagnostics layer has both soundness and completeness results. `diagnosticIssues_sound` says every reported `Issue` satisfies the corresponding proposition `IssueHolds A i`. The reporting lemmas show that kernel violations, evidence conflicts, and misaligned goals are reported when they hold. `archOk_eq_true_iff` states that `archOk A = true` is equivalent to `WellFormed A ∧ Aligned A`. If `diagnosticIssues A` is empty, the model is well formed and aligned. The converse also holds for those conditions.

One detail is easy to miss. `diagnosticIssues` includes advisory `crossOwnerRead` warnings. A model can have an empty diagnostic list only if it has no such warnings, but `archOk` ignores those warnings by design. If you need cross-owner reads to block a build, enable the policy check.

### Trade-study predicates match their meanings

The basic trade-study predicates have reflection lemmas. Achievability, compatibility, forced trade-off, infeasibility, dominance, option alignment, chosen-option alignment, and report membership each have a theorem connecting the Boolean function to a proposition. For example:

```lean
theorem forcedTradeoff_eq_true_iff (S : TradeStudy) (gid hid : Id) :
    forcedTradeoff S gid hid = true ↔ ForcedTradeoff S gid hid

theorem dominates_eq_true_iff (S : TradeStudy) (better worse : DesignOption) :
    dominates S better worse = true ↔ Dominates S better worse
```

Dominance only quantifies over declared goals. If an option's `satisfies` list contains a goal ID that is not in the architecture, dominance ignores it. Validation rejects unknown and duplicate goal IDs. The raw report functions still work on unvalidated input, which is why the library also provides `tradeStudyProblems` and `checkTradeStudy`.

Duplicate option IDs get special treatment. `chosenDominatedBy` does not filter by option ID, so a duplicate option with a strictly stronger set of satisfied goals can appear as a dominator. Validation rejects duplicate options through `TradeStudyProblem.duplicateOption`, and the example theorem `duplicateOption_dominator_not_hidden` shows that raw analysis can still report the duplicate dominator.

### Validation and gate acceptance

Validation collects kernel violations, duplicate references, dangling references, and local constraint failures into a list. The main theorem says `architectureValid A = true` exactly when `architectureValidationProblems A = []`. `checkArchitecture` returns either an error list or a `CheckedArchitecture` wrapper carrying a proof that the list is empty. `checkedArchitecture_kernelOk` derives kernel well-formedness from that proof.

The gate report combines several checks. `gateReport P A` contains the policy profile, validation status, kernel status, alignment, `archOk`, the problem lists, invalid assessments, policy violations, waived policy violations, and the final acceptance flag. `gateReport_accepted_iff` states that acceptance holds exactly when validation passes, `archOk` passes, and the unwaived policy violation list is empty. Trade studies have a parallel theorem, `tradeStudyGateReport_accepted_iff`.

Validation has an independent specification in `Architecture.Specs.Validation`. `DuplicateEntitySpec`, `DanglingReferenceSpec`, and `InvalidConstraintSpec` describe the finding types over declared lists and raw model fields, and `ValidationProblemSpec` combines them with `WellFormed`. The theorem `mem_architectureValidationProblems_iff` proves that the executable problem list contains exactly the specified findings, while `architectureValidationProblems_eq_nil_iff` and `architectureValid_eq_true_iff_spec` prove that validation passes exactly when no specified finding exists. Trade-study validation uses `TradeStudyProblemSpec` and `VariantProblemSpec`; `mem_tradeStudyProblems_iff`, `tradeStudyProblems_eq_nil_iff`, and `tradeStudyWellFormed_eq_true_iff_spec` reflect `tradeStudyProblems` and `tradeStudyWellFormed`. Variant mismatches are specified by `VariantMismatchSpec`, with `mem_derivedSatisfiedGoals_iff`, `mem_variantMismatches_iff`, and `mem_variantProblems_iff` connecting derived goals, mismatches, and the variant problem list.

`Architecture.Specs.Policy` specifies policy findings and waivers. `RawPolicyViolationSpec` covers each `PolicyViolation` constructor with its enabling policy flag and the corresponding domain specification, including `CoverageShortfallAt` for coverage failures and `SelfConnectorSpec` for self-connectors. `mem_rawPolicyViolations_iff` proves raw membership matches. `WaiverAppliesSpec` states that the waiver is unexpired, its optional rule matches, and its subject matches. `waiverApplies_eq_true_iff` reflects the waiver matcher. `UnwaivedPolicyViolationSpec` and `WaivedPolicyViolationSpec` split raw findings by the absence or presence of a matching waiver; `mem_policyViolations_iff` and `mem_waivedPolicyViolations_iff` prove the filtered lists match. `GateAcceptedSpec` and `gateReport_accepted_iff_spec` state that gate acceptance holds exactly when no validation problem exists, the architecture is well formed and aligned, and every raw policy violation has a matching active waiver. `tradeStudyPolicyProblems` uses `VariantCoverageProblemSpec`, `OptionCoverageProblemSpec`, and `TradeStudyPolicyProblemSpec`, with `mem_tradeStudyPolicyProblems_iff` and `tradeStudyGateReport_accepted_iff_spec` covering the trade-study gate. `RuntimeReportCleanSpec` and `runtimeReconciliationReportWith_clean_eq_true_iff` give the same declarative account for reconciliation report cleanliness.

The gate theorems now connect a Boolean report flag to declarative findings rather than only to the emptiness of executable lists. The specifications still describe a finite model and the declared policy profile; they do not prove that the declared policy is the right policy for a team.

### Verified information flow, protocols, refinement, conformance, and attestation

Five newer layers are proved and exposed through the `--verified` profile where applicable:

- **Transitive information flow (IFC) and declassifiers** (`Architecture/Semantics/InformationFlow.lean`, `Architecture/Specs/InformationFlow.lean`). Taint propagates from stores through components and multi-hop `sync` and `async` connectors, with bounded-by-unbounded-walk search and declassifiers that admit an approved, unexpired classification downgrade. `ifcPolicyOk_eq_true_iff_nonInterference` relates the executable check to a non-interference specification: no classified store reaches a component without sufficient clearance or a valid declassifier. The walk is unbounded over the declared graph, not just one hop.
- **Behavioral protocols and synchronous deadlock freedom** (`Protocols.lean`, `Specs/Protocols.lean`). The layer requires idempotency for `atLeastOnce` delivery on asynchronous connectors, reverse-direction endpoint checks for saga compensators, and rejects components on cycles of synchronous connectors. `protocolsOk_eq_true_iff` reflects the raw check; `hasSyncCycleFrom_iff_cycle` relates the bounded search to the existence of a positive-length synchronous return walk, and `protocolsOk_eq_true_iff_of_declared` states the policy theorem for validated models with all endpoints declared.
- **Compositional refinement and expand-contract migrations** (`Refinement.lean`, `Specs/Refinement.lean`). `refines` checks a mapping from concrete to abstract components, stores, units, and placements. `refines_preserves_write_sovereignty` proves that a valid refinement preserves store write sovereignty, and `safeMigrationPlan_all_wellFormed` proves that a plan of steps free of breaking port removals, breaking contract changes, and unmigrated store ownership changes keeps every intermediate model well formed.
- **Code-to-architecture conformance** (`Conformance.lean`, `Specs/Conformance.lean`). `conformanceIssues` compares extracted facts with a declared specification and flags undeclared components, module dependencies, store writes and reads, ports, and contract version drift. `conforms_preserves_write_sovereignty` proves that conforming to a write-sovereign specification preserves write sovereignty.
- **Cryptographic attestation** (`Attestation.lean`, `Specs/Attestation.lean`). Pure Lean implementations of SHA-256 and RFC 2104/4231 HMAC-SHA256 (checked against standard vectors at startup) verify `hmac-sha256` and `sha256-envelope` assessment signatures against declared `attesters`. `attesterFor_eq_iff`, `assessmentSignatureValid_eq_true_iff`, `mem_unverifiedAttestationAssessments_iff`, and `attestationsOk_eq_true_iff` connect the executable checks to declarative attestation predicates. This is symmetric key verification against declared keys; asymmetric Ed25519/Sigstore verification still requires an external verifier.

## Independent specifications and test-only boundaries

An independent specification states a rule directly over the model without calling the checker it is meant to describe. A reflection theorem then proves the executable function agrees with that rule. The `Architecture/Specs` modules add that layer.

Evidence provenance is specified by `AssessmentProvenanceSpec`: the source is declared, the artifact version matches, the recorded time is not in the future, and any expiry is not before `asOf`. `assessmentProvenanceValid_eq_true_iff` connects it to the executable check. Contracts are specified by `ContractCompatibleSpec` and `ContractsOkSpec`; `contractsOk_eq_true_iff` proves the policy check matches. Quantitative checks use `ThresholdIssueForSpec`, `ThresholdIssueSpec`, and `QuantitativeOkSpec`; membership and `quantitativeOk_eq_true_iff` prove the threshold checker matches. Governance uses one predicate per finding, membership lemmas for each list function, and `governancePolicyOk_eq_true_iff`.

Deployment now uses `EnvironmentOfUnitSpec`, `FailureDomainOfUnitSpec`, `DomainOfComponentSpec`, `DistinctDomainsCount`, `ReplicaDeficitSpec`, `SeparationViolatedSpec`, `UnitMissingEnvironmentSpec`, `UnitMissingFailureDomainSpec`, `ProductionEnvironmentIssueSpec`, and `DeploymentPolicyOkSpec`. The membership lemmas and `deploymentPolicyOk_eq_true_iff` prove the deployment checker matches those definitions.

Module policy uses `ModuleLayerLookup`, `LayerRankLookup`, `DependencyLayerViolationSpec`, `CyclicModuleSpec`, `LayerOrderOkSpec`, and `ModulePolicyOkSpec`. The lookup and membership theorems `moduleLayerOf_eq_iff`, `layerRankOf_eq_iff`, `dependencyLayerViolation_eq_true_iff`, `mem_layerViolations_iff`, `hasDependencyCycleFrom_eq_true_iff`, and `mem_cyclicModules_iff` prove the executable checks match those specifications, and `modulePolicyOk_eq_true_iff` gives the policy reflection. The reachability relation `ReachesIn` is a finite walk relation; `hasDependencyCycleFrom_iff_cycle` proves that for declared dependencies the bounded search finds exactly positive-length return walks, and `modulePolicyOk_eq_true_iff_of_declared` states the policy theorem under that assumption.

Security now uses independent predicates for clearances, store classifications, component zones, port owners, trust levels, data-access findings, cross-zone connectors, gateway approvals, trust downgrades, unauthorized connectors, and `SecurityPolicyOkSpec`. The membership lemmas and `securityPolicyOk_eq_true_iff` prove the executable security checks match those definitions. Transitive information flow is handled separately by the information-flow layer above. The security layers still do not model authentication, authorization, encryption, or threat actors.

Weighted analysis now uses `GoalWeightLookup`, `WeightedOptionLookup`, `PartialScoreLookup`, `LowerTermSpec`, `UpperTermSpec`, `UtilityLowerSpec`, `UtilityUpperSpec`, `RobustlyDominatesSpec`, and `ChosenOptionSpec`. The theorems `goalWeightFor_eq_iff`, `weightedOptionFor_eq_iff`, `partialScoreFor_eq_iff`, `utilityLower_eq_iff`, `utilityUpper_eq_iff`, `robustlyDominates_eq_true_iff`, `mem_weightedChosenDominatedBy_iff`, and `mem_weightedFrontier_iff` prove the executable weighted analysis matches those definitions.

Runtime reconciliation uses `ExpectedArtifactVersionSpec`, `ExpectedArtifactDigestSpec`, `DeclaredEnvironmentSpec`, `PlacedSpec`, `PairCountSpec`, `PairConflictSpec`, `ObsIssueSpec`, `MissingPlacementSpec`, `MissingComponentSpec`, and `RuntimeIssueSpec`. The membership theorems `mem_runtimeIssueForObservation_iff`, `mem_runtimeIssuesFor_iff`, and `mem_runtimeIssues_iff` prove the executable reconciliation checks match those propositions; `runtimeIssuesFor_eq_nil_iff` and `runtimeIssues_eq_nil_iff` connect an empty issue list to the absence of any specified issue. `RuntimeReportCleanSpec` combines an accepted gate with no specified runtime issue, and `runtimeReconciliationReportWith_clean_eq_true_iff` proves the report's `clean` flag matches that specification.

The example modules contain concrete `decide` tests for the semantic checks. The CLI contract script `scripts/check_schemas.py` runs additional acceptance, rejection, waiver, baseline, freshness, and reconciliation cases against the compiled binary. JSON parsing, default merging, schema checks, CLI envelopes, and baseline application remain boundary behavior covered by tests rather than general Lean reflection theorems.

## Where the model stops

### Evidence is declared metadata, with symmetric attestation built in

Strict policy requires `expiresAt`, `artifactDigest`, `commit`, and `issuer` on assessments, and validates that the timestamps line up with the trusted `--as-of` value. It does not download an artifact, compute its digest, or prove that the assessment is true. Treat the binding fields as declarations from your CI or review process.

The `--verified` profile adds cryptographic attestation verification: symmetric RFC 2104/4231 HMAC-SHA256 and SHA-256 envelope signatures are verified in pure Lean against the declared `attesters` list. Asymmetric Ed25519 and Sigstore verification are not built in and still require an external verifier. Declared attester keys are trusted inputs from the model.

The CLI overrides `A.asOf` with the value from `--as-of`. That prevents a submitted JSON file from extending its own evidence lifetime. Direct Lean callers control `A.asOf` themselves, so the trusted-time guarantee belongs to the CLI boundary, not to the pure `gateReport` function.

### Runtime observations are caller input

`RuntimeObservation` values come from a file supplied to the CLI. The checker compares them with declared placements, expected component artifacts, and environment labels. It checks that the observation has a source and collection time and that the age is within `--max-observation-age`. It cannot prove that the collector ran, that the file was not edited, or that the observation reflects the running system.

### Source extraction is external and fact-level

The Lean library itself does not parse source code, import graphs, Terraform, Kubernetes manifests, OpenAPI documents, C4 models, or service catalogs. The repository ships optional zero-dependency Python extractors (`tools/extractors/extract_all.py`) for Python/TypeScript/Rust/Go code facts, SQL and annotations, Kubernetes YAML, and OpenAPI 3.x; their output is an ordinary model JSON that `check-conformance` can compare with a spec and `reconcile-architecture` can use for observations. Extraction is heuristic and boundary-tested, not proved. A finished model can be internally consistent and still be wrong about the real system if an important component or dependency was omitted. Reports describe the submitted model and extracted facts, not the deployed system.

### Some checks are intentionally bounded

The module cycle check starts from a module's one-step successors and expands for at most `A.modules.length + 1` steps. It searches cycles in the declared dependency graph and ignores external libraries. The exact bounded reflection `hasDependencyCycleFrom_eq_true_iff` holds for any raw model; the unbounded cycle completeness theorem `hasDependencyCycleFrom_iff_cycle` assumes every dependency endpoint is declared in `A.modules`, matching the validated model invariant. The synchronous protocol cycle check uses the same bounded-expansion pattern, with `hasSyncCycleFrom_iff_cycle` providing unbounded completeness for declared endpoints. Information-flow reachability, conformance, refinement, and migration checks are decided over finite declared lists. Port contracts compare only name, major, and minor. Deployment checks labels, replica counts, and failure domains, not network topology or regional availability. Security checks declared classifications and zones, not runtime permissions. Weighted analysis uses `Nat` intervals and treats missing scores or weights as zero.

### JSON and policy boundaries

The JSON parser rejects unknown keys at every object level before default merging. The schemas are closed, and the independent script validates examples, reports, errors, baselines, and policy files. The Lean development still does not contain a general JSON parser proof or a round-trip theorem. Parsing, defaulting, and CLI behavior are covered by tests instead.

Waivers suppress matching policy violations when they are unexpired, the optional rule matches, and the subject matches. Suppressed findings appear in `waivedPolicyViolations`. Baselines store SHA-256 fingerprints of validation, policy, and goal findings, and the CLI accepts only recorded fingerprints. Kernel violations cannot be baselined. Baseline behavior lives in the CLI and is tested there; it is not a new kernel rule.

### Non-vacuity and completeness

`Aligned A` is vacuously true when a model has no goals. The `substantive` kernel axiom rejects empty descriptions, and validation includes kernel violations, so a gate run cannot accept an empty model by accident.

The library decides a finite fragment over the model and evidence you submit. It does not prove arbitrary properties of programs or architectures, and it does not claim deductive completeness. If a property is not represented in the carrier or the policy, the checker has nothing to say about it. [Coverage](05-coverage.md) describes which areas are represented and which are left out.
