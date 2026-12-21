import Std
import Architecture.Kernel.Witness
import Architecture.Semantics.Policy
import Architecture.Examples.Tradeoffs

namespace Architecture.Examples.Assurance

open Architecture

def verifiedArchitecture : Architecture :=
  { baseArchitecture with
    modules := [⟨"web-mod"⟩, ⟨"orders-mod"⟩]
    layers := [⟨"application", 2⟩, ⟨"domain", 1⟩]
    moduleLayers :=
      [ ⟨"web-mod", "application"⟩
      , ⟨"orders-mod", "domain"⟩ ]
    moduleDependencies := [⟨"web-mod", "orders-mod"⟩]
    portContracts :=
      [ ⟨"web.orders.req", "orders-api", 1, 1⟩
      , ⟨"orders.api.prov", "orders-api", 1, 2⟩ ]
    environments := [⟨"prod", .production⟩]
    environmentUnits := [⟨"prod-cluster", "prod"⟩]
    failureDomains := [⟨"zone-a", .zone⟩]
    unitDomains := [⟨"prod-cluster", "zone-a"⟩]
    replicaPolicies := [⟨"web", 1⟩, ⟨"orders", 1⟩]
    trustZones := [⟨"edge", 0⟩, ⟨"core", 2⟩]
    componentZones := [⟨"web", "edge"⟩, ⟨"orders", "core"⟩]
    dataClassifications := [⟨"orders.db", .confidentialData⟩]
    componentClearances :=
      [ ⟨"web", .publicData⟩
      , ⟨"orders", .confidentialData⟩ ]
    zoneGateways := [⟨"web-to-orders", true, some "team-compliance", some 200⟩]
    scenarioThresholds := [⟨"checkout-latency", "ms", .atMost, 150⟩]
    decisionRecords :=
      [ ⟨"d-sync-checkout", .accepted, "Synchronous checkout keeps ordering explicit."⟩ ]
    decisionLinks := [⟨"d-sync-checkout", "orders", .component⟩]
    lifecycle :=
      [ ⟨"web", .active, 0, none⟩
      , ⟨"orders", .active, 0, none⟩ ] }

theorem verifiedArchitecture_valid : architectureValid verifiedArchitecture = true := by
  decide

theorem verifiedArchitecture_strict_accepted :
    (gateReport PolicyProfile.strict verifiedArchitecture).accepted = true := by
  decide

theorem verifiedArchitecture_strict_no_violations :
    policyViolations PolicyProfile.strict verifiedArchitecture = [] := by
  decide

/-- A variant whose derived satisfied goals are exactly `["latency"]`. -/
def latencyOnlyVariant : Architecture :=
  { tradeArchitecture with
    assessments :=
      [ ⟨"s-latency", .pass, "ci-checkout", 1, 50, some 200, some 120, some "ms", some "sha256:artifact", some "commit-main", some "ci-checkout", some "sig-main"⟩
      , ⟨"s-cost", .fail, "ci-checkout", 1, 50, some 200, some 120, some "ms", some "sha256:artifact", some "commit-main", some "ci-checkout", some "sig-main"⟩
      , ⟨"s-audit", .fail, "ci-checkout", 1, 50, some 200, some 120, some "ms", some "sha256:artifact", some "commit-main", some "ci-checkout", some "sig-main"⟩ ] }

/-- A variant whose derived satisfied goals are exactly `["cost", "audit"]`. -/
def costAuditVariant : Architecture :=
  { tradeArchitecture with
    assessments :=
      [ ⟨"s-latency", .fail, "ci-checkout", 1, 50, some 200, some 120, some "ms", some "sha256:artifact", some "commit-main", some "ci-checkout", some "sig-main"⟩
      , ⟨"s-cost", .pass, "ci-checkout", 1, 50, some 200, some 120, some "ms", some "sha256:artifact", some "commit-main", some "ci-checkout", some "sig-main"⟩
      , ⟨"s-audit", .pass, "ci-checkout", 1, 50, some 200, some 120, some "ms", some "sha256:artifact", some "commit-main", some "ci-checkout", some "sig-main"⟩ ] }

theorem latencyOnly_derived :
    derivedSatisfiedGoals latencyOnlyVariant = ["latency"] := by
  decide

theorem costAudit_derived :
    derivedSatisfiedGoals costAuditVariant = ["cost", "audit"] := by
  decide

def variantStudy : TradeStudy where
  architecture := tradeArchitecture
  options :=
    [ ⟨"latencyOnly", ["latency"]⟩
    , ⟨"costAudit", ["cost", "audit"]⟩ ]
  chosen := some "costAudit"
  variants :=
    [ ⟨"latencyOnly", latencyOnlyVariant⟩
    , ⟨"costAudit", costAuditVariant⟩ ]

theorem variantStudy_well_formed :
    tradeStudyWellFormed variantStudy = true := by
  decide

theorem variantStudy_strict_accepted :
    (tradeStudyGateReport PolicyProfile.strict variantStudy).accepted = true := by
  decide

def mismatchedVariantStudy : TradeStudy :=
  { variantStudy with
    options :=
      [ ⟨"latencyOnly", ["latency", "cost"]⟩
      , ⟨"costAudit", ["cost", "audit"]⟩ ] }

theorem mismatchedVariant_reported :
    TradeStudyProblem.variantSatisfactionMismatch "latencyOnly" "cost" ∈
      tradeStudyProblems mismatchedVariantStudy := by
  decide

theorem mismatchedVariant_not_accepted :
    (tradeStudyGateReport PolicyProfile.strict mismatchedVariantStudy).accepted = false := by
  decide

end Architecture.Examples.Assurance

namespace Architecture.Examples.Assurance

open Architecture

theorem base_minimal_gate_accepted :
    (gateReport PolicyProfile.minimal baseArchitecture).accepted = true := by
  decide

theorem base_standard_gate_rejected :
    (gateReport PolicyProfile.standard baseArchitecture).accepted = false := by
  decide

theorem base_standard_missing_record :
    PolicyViolation.missingDecisionRecord "d-sync-checkout" ∈
      policyViolations PolicyProfile.standard baseArchitecture := by
  decide

def moduleOnlyPolicy : PolicyProfile :=
  { PolicyProfile.minimal with requireModulePolicy := true }

theorem reverseLayer_policy_reports :
    PolicyViolation.layerViolation ⟨"orders-mod", "web-mod"⟩ ∈
      policyViolations moduleOnlyPolicy
        Architecture.Examples.Modules.reverseLayerArchitecture := by
  decide

def contractsOnlyPolicy : PolicyProfile :=
  { PolicyProfile.minimal with requireConnectorContracts := true }

theorem badContract_policy_reports :
    PolicyViolation.incompatiblePortContract "web-to-orders" ∈
      policyViolations contractsOnlyPolicy
        Architecture.Examples.Contracts.minorMismatchContractsArchitecture := by
  decide

def deploymentOnlyPolicy : PolicyProfile :=
  { PolicyProfile.minimal with requireDeploymentDomains := true }

theorem replicaDeficit_policy_reports :
    PolicyViolation.replicaDeficit "orders" ∈
      policyViolations deploymentOnlyPolicy
        Architecture.Examples.Deployment.singleDomainOrdersArchitecture := by
  decide

def securityOnlyPolicy : PolicyProfile :=
  { PolicyProfile.minimal with requireSecurityPolicy := true }

theorem dataAccess_policy_reports :
    PolicyViolation.dataAccessViolation
        ⟨"web", "orders.db", .publicData, .confidentialData⟩ ∈
      policyViolations securityOnlyPolicy
        Architecture.Examples.Security.webReadsOrdersArchitecture := by
  decide

def quantitativeOnlyPolicy : PolicyProfile :=
  { PolicyProfile.minimal with requireQuantitativeTargets := true }

theorem threshold_policy_reports :
    PolicyViolation.thresholdIssue (.thresholdViolation "checkout-latency" 120) ∈
      policyViolations quantitativeOnlyPolicy
        (Architecture.Examples.Quantitative.withThreshold 100) := by
  decide

end Architecture.Examples.Assurance

namespace Architecture.Examples.Assurance

open Architecture

/-- The kernel permits self-connectors; `forbidSelfConnectors` makes it a
policy violation. -/
def selfConnectorArchitecture : Architecture :=
  { baseArchitecture with
    ports := baseArchitecture.ports ++ [⟨"web.self.prov", "web", .provided⟩]
    connectors :=
      baseArchitecture.connectors ++
        [⟨"self-loop", "web.orders.req", "web.self.prov", .sync⟩] }

theorem selfConnector_kernel_ok :
    kernelOk selfConnectorArchitecture = true := by
  decide

def selfConnectorPolicy : PolicyProfile :=
  { PolicyProfile.minimal with forbidSelfConnectors := true }

theorem selfConnector_policy_reported :
    PolicyViolation.selfConnector "self-loop" ∈
      policyViolations selfConnectorPolicy selfConnectorArchitecture := by
  decide

def twoDecisionCoveragePolicy : PolicyProfile :=
  { PolicyProfile.minimal with minDecisions := 2 }

theorem coverageShortfall_reported :
    PolicyViolation.coverageShortfall ⟨.decisions, 2, 1⟩ ∈
      policyViolations twoDecisionCoveragePolicy baseArchitecture := by
  decide

end Architecture.Examples.Assurance

namespace Architecture.Examples.Assurance

open Architecture

/-- Strict policy requires security metadata to be present, not merely free of
local violations when the sections are omitted. -/
def verifiedWithoutSecurity : Architecture :=
  { verifiedArchitecture with
    componentZones := []
    componentClearances := []
    dataClassifications := []
    zoneGateways := [] }

theorem strict_rejects_missing_security_coverage :
    PolicyViolation.coverageShortfall ⟨.componentZones, 2, 0⟩ ∈
      policyViolations PolicyProfile.strict verifiedWithoutSecurity := by
  decide

theorem strict_rejects_verifiedWithoutSecurity :
    (gateReport PolicyProfile.strict verifiedWithoutSecurity).accepted = false := by
  decide

/-- Strict policy requires lifecycle and module metadata as well as thresholds
and replica policies. -/
theorem strict_rejects_missing_threshold_coverage :
    PolicyViolation.coverageShortfall ⟨.scenarioThresholds, 1, 0⟩ ∈
      policyViolations PolicyProfile.strict
        { verifiedArchitecture with scenarioThresholds := [] } := by
  decide

theorem strict_rejects_missing_module_coverage :
    PolicyViolation.coverageShortfall ⟨.modules, 1, 0⟩ ∈
      policyViolations PolicyProfile.strict
        { verifiedArchitecture with modules := [] } := by
  decide

theorem strict_rejects_missing_lifecycle_coverage :
    PolicyViolation.coverageShortfall ⟨.lifecycle, 2, 0⟩ ∈
      policyViolations PolicyProfile.strict
        { verifiedArchitecture with lifecycle := [] } := by
  decide

theorem strict_rejects_missing_replica_policy_coverage :
    PolicyViolation.coverageShortfall ⟨.replicaPolicies, 2, 0⟩ ∈
      policyViolations PolicyProfile.strict
        { verifiedArchitecture with replicaPolicies := [] } := by
  decide

/-- Quantitative policy checks every provenance-valid passing assessment:
one measured pass does not excuse a second unmeasured pass. -/
def mixedMeasurementArchitecture : Architecture :=
  { (Architecture.Examples.Quantitative.withThreshold 150) with
    assessments :=
      baseArchitecture.assessments ++
        [⟨"checkout-latency", .pass, "ci-checkout", 1, 60, some 200, none, none, some "sha256:artifact", some "commit-main", some "ci-checkout", some "sig-main"⟩] }

theorem mixed_pass_reports_missing_measurement :
    quantitativeIssues mixedMeasurementArchitecture =
      [.missingMeasuredValue "checkout-latency"] := by
  decide

end Architecture.Examples.Assurance
