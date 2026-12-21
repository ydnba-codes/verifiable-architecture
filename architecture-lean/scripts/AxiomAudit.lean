import Architecture

/-!
Axiom audit. Run with `lake env lean scripts/AxiomAudit.lean`.
The expected output lists only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) or no axioms at all.
No project-specific `axiom`, `sorry`, `admit`, or `native_decide` is used.
-/

open Architecture

#print axioms kernel_consistent
#print axioms kernel_consistent_no_violations
#print axioms kernel_independent
#print axioms independent_substantive
#print axioms removing_any_axiom_enlarges_models
#print axioms diagnosticIssues_sound
#print axioms kernelViolation_reported
#print axioms evidenceConflict_reported
#print axioms misalignedGoal_reported
#print axioms clean_implies_wellFormed_and_aligned
#print axioms archOk_eq_true_iff
#print axioms chosenCriticalAligned_iff_exists
#print axioms chosenRequiredAligned_iff_exists
#print axioms chosenFullyAligned_iff_exists
#print axioms forcedTradeoff_eq_true_iff
#print axioms dominates_eq_true_iff
#print axioms mem_chosenDominatedBy_iff
#print axioms mem_sacrificedGoals_iff
#print axioms mem_sacrificedByChosen_iff
#print axioms Architecture.Examples.base_diagnosticIssues_nil
#print axioms Architecture.Examples.sharedDatabase_reports_sovereignty
#print axioms Architecture.Examples.sharedDatabase_reports_crossOwnerRead
#print axioms Architecture.Examples.contradictory_reports_conflict
#print axioms Architecture.Examples.misaligned_reports_violated_goal
#print axioms Architecture.Examples.prebuild_prebuildReady
#print axioms Architecture.Examples.empty_reports_substantive
#print axioms Architecture.Examples.emptyArchitecture_not_ok
#print axioms Architecture.Examples.tradeArchitecture_clean
#print axioms Architecture.Examples.overconstrained_critical_conflict
#print axioms Architecture.Examples.overconstrained_forced_latency_cost
#print axioms Architecture.Examples.dominated_chosen_dominated
#print axioms Architecture.Examples.aligned_all_good

-- Validation, policy gates, CLI-facing reports, and assurance examples
#print axioms checkArchitecture_ok_iff
#print axioms checkedArchitecture_kernelOk
#print axioms checkTradeStudy_ok_iff
#print axioms gateReport_accepted_iff
#print axioms tradeStudyGateReport_accepted_iff
#print axioms Architecture.Examples.Validation.base_architecture_valid
#print axioms Architecture.Examples.Validation.duplicateOption_dominator_not_hidden
#print axioms Architecture.Examples.Validation.staleAssessment_ignored
#print axioms Architecture.Examples.Assurance.verifiedArchitecture_strict_accepted
#print axioms Architecture.Examples.Assurance.variantStudy_strict_accepted
#print axioms Architecture.Examples.Assurance.mismatchedVariant_not_accepted
#print axioms checkTradeStudy_ok_sound
-- Independent specifications and reflection lemmas
#print axioms Architecture.assessmentProvenanceValid_eq_true_iff
#print axioms Architecture.governancePolicyOk_eq_true_iff
#print axioms Architecture.contractsOk_eq_true_iff
#print axioms Architecture.QuantitativeProof.quantitativeOk_eq_true_iff
#print axioms Architecture.deploymentPolicyOk_eq_true_iff
#print axioms Architecture.SecurityProof.mem_dataAccessViolations_iff
#print axioms Architecture.SecurityProof.mem_unauthorizedCrossZoneConnectors_iff
#print axioms Architecture.SecurityProof.securityPolicyOk_eq_true_iff
-- Weighted-analysis specifications
#print axioms Architecture.goalWeightFor_eq_iff
#print axioms Architecture.weightedOptionFor_eq_iff
#print axioms Architecture.partialScoreFor_eq_iff
#print axioms Architecture.utilityLower_eq_iff
#print axioms Architecture.utilityUpper_eq_iff
#print axioms Architecture.robustlyDominates_eq_true_iff
#print axioms Architecture.chosenOption_eq_iff
#print axioms Architecture.mem_weightedChosenDominatedBy_iff
#print axioms Architecture.mem_weightedFrontier_iff
-- Runtime reconciliation specifications
#print axioms Architecture.expectedArtifactVersion_eq_iff
#print axioms Architecture.expectedArtifactDigest_eq_iff
#print axioms Architecture.declaredEnvironmentOfUnit_eq_iff
#print axioms Architecture.mem_runtimeIssueForObservation_iff
#print axioms Architecture.mem_runtimeIssuesFor_iff
#print axioms Architecture.mem_runtimeIssues_iff
#print axioms Architecture.runtimeIssuesFor_eq_nil_iff
-- Module-layer specifications and cycle completeness
#print axioms Architecture.moduleLayerOf_eq_iff
#print axioms Architecture.layerRankOf_eq_iff
#print axioms Architecture.mem_layerViolations_iff
#print axioms Architecture.hasDependencyCycleFrom_eq_true_iff
#print axioms Architecture.hasDependencyCycleFrom_iff_cycle
#print axioms Architecture.mem_cyclicModules_iff
#print axioms Architecture.modulePolicyOk_eq_true_iff
#print axioms Architecture.modulePolicyOk_eq_true_iff_of_declared
-- Structural validation and trade-study problem specifications
#print axioms Architecture.mem_architectureValidationProblems_iff
#print axioms Architecture.architectureValidationProblems_eq_nil_iff
#print axioms Architecture.architectureValid_eq_true_iff_spec
#print axioms Architecture.mem_tradeStudyProblems_iff
#print axioms Architecture.tradeStudyProblems_eq_nil_iff
#print axioms Architecture.tradeStudyWellFormed_eq_true_iff_spec
-- Policy, waiver, gate, and runtime-report specifications
#print axioms Architecture.mem_rawPolicyViolations_iff
#print axioms Architecture.waiverApplies_eq_true_iff
#print axioms Architecture.mem_policyViolations_iff
#print axioms Architecture.mem_waivedPolicyViolations_iff
#print axioms Architecture.gateReport_accepted_iff_spec
#print axioms Architecture.runtimeReconciliationReportWith_clean_eq_true_iff
#print axioms Architecture.mem_tradeStudyPolicyProblems_iff
#print axioms Architecture.tradeStudyGateReport_accepted_iff_spec
#print axioms Architecture.mem_variantProblems_iff
#print axioms Architecture.mem_tradeStudyPolicyProblems_iff
#print axioms Architecture.tradeStudyPolicyProblems_eq_nil_iff
#print axioms Architecture.runtimeReconciliationReport_clean_eq_true_iff
