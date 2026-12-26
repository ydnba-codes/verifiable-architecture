import Std
import Lean.Data.Json
import Architecture.Semantics.Validation
import Architecture.Semantics.Modules
import Architecture.Semantics.Contracts
import Architecture.Semantics.Deployment
import Architecture.Semantics.Security
import Architecture.Semantics.Quantitative
import Architecture.Semantics.Governance
import Architecture.Semantics.Weighted
import Architecture.Semantics.Diagnostics
import Architecture.Semantics.TradeReport
import Architecture.Semantics.InformationFlow
import Architecture.Semantics.Protocols
import Architecture.Semantics.Attestation

namespace Architecture

open Lean

inductive CoverageMetric where
  | components
  | goals
  | scenarios
  | decisions
  | componentZones
  | componentClearances
  | storeClassifications
  | scenarioThresholds
  | modules
  | lifecycle
  | replicaPolicies
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure CoverageShortfall where
  metric : CoverageMetric
  required : Nat
  actual : Nat
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Configurable policy on top of the kernel and validation checks. -/
structure PolicyProfile where
  requireOwnerPrincipals : Bool := true
  requireDecisionRecords : Bool := false
  requireDecisionLinks : Bool := false
  requireNoCrossOwnerReads : Bool := false
  requireModulePolicy : Bool := false
  forbidSelfConnectors : Bool := false
  requireConnectorContracts : Bool := false
  requireDeploymentDomains : Bool := false
  requireSecurityPolicy : Bool := false
  requireQuantitativeTargets : Bool := false
  rejectExpiredWaivers : Bool := true
  rejectRetiredInUse : Bool := true
  rejectDeprecatedWithoutReplacement : Bool := false
  rejectIncompleteMigrations : Bool := false
  requireOptionVariants : Bool := false
  requireModuleCoverage : Bool := false
  requireLifecycleCoverage : Bool := false
  requireEvidenceExpiry : Bool := false
  requireEvidenceBinding : Bool := false
  requireInformationFlow : Bool := false
  requireProtocolSafety : Bool := false
  requireCryptographicAttestation : Bool := false
  minComponents : Nat := 0
  minGoals : Nat := 0
  minScenarios : Nat := 0
  minDecisions : Nat := 0
  minTradeOptions : Nat := 0
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Only minimal hygiene: optional owner-principal, waiver and retirement checks off. -/
def PolicyProfile.minimal : PolicyProfile where
  requireOwnerPrincipals := false
  rejectExpiredWaivers := false
  rejectRetiredInUse := false

/-- Practical default: declared principals, decision records/links, module
policy, and retired/expired hygiene. -/
def PolicyProfile.standard : PolicyProfile where
  requireOwnerPrincipals := true
  requireDecisionRecords := true
  requireDecisionLinks := true
  requireModulePolicy := true
  rejectExpiredWaivers := true
  rejectRetiredInUse := true
  minComponents := 1
  minGoals := 1
  minScenarios := 1

/-- All policy checks enabled, including contracts, deployment domains,
security, quantitative thresholds, and architecture variants for options. -/
def PolicyProfile.strict : PolicyProfile where
  requireOwnerPrincipals := true
  requireDecisionRecords := true
  requireDecisionLinks := true
  requireNoCrossOwnerReads := true
  requireModulePolicy := true
  forbidSelfConnectors := true
  requireConnectorContracts := true
  requireDeploymentDomains := true
  requireSecurityPolicy := true
  requireQuantitativeTargets := true
  rejectExpiredWaivers := true
  rejectRetiredInUse := true
  rejectDeprecatedWithoutReplacement := true
  rejectIncompleteMigrations := true
  requireOptionVariants := true
  requireModuleCoverage := true
  requireLifecycleCoverage := true
  requireEvidenceExpiry := true
  requireEvidenceBinding := true
  minComponents := 1
  minGoals := 1
  minScenarios := 1
  minDecisions := 1
  minTradeOptions := 2

def PolicyProfile.verified : PolicyProfile := { PolicyProfile.strict with requireInformationFlow := true, requireProtocolSafety := true, requireCryptographicAttestation := true }

inductive PolicyViolation where
  | ownerNotPrincipal (entry : OwnerOf)
  | missingDecisionRecord (decision : Id)
  | missingDecisionLink (decision : Id)
  | expiredWaiver (waiver : Id)
  | retiredComponentInUse (component : Id)
  | deprecatedWithoutReplacement (component : Id)
  | incompleteMigration (migration : Id)
  | crossOwnerReadIssue (reader : Id) (store : Id) (owner : Id)
  | layerViolation (dependency : ModuleDependency)
  | dependencyCycle (module_ : Id)
  | missingPortContract (connector : Id)
  | incompatiblePortContract (connector : Id)
  | replicaDeficit (component : Id)
  | separationViolation (requirement : SeparationRequirement)
  | unitMissingEnvironment (unit : Id)
  | unitMissingFailureDomain (unit : Id)
  | productionEnvironmentWithoutFailureDomain (environment : Id)
  | dataAccessViolation (violation : DataAccessViolation)
  | unauthorizedCrossZone (connector : Id)
  | thresholdIssue (issue : ThresholdIssue)
  | selfConnector (connector : Id)
  | coverageShortfall (shortfall : CoverageShortfall)
  | evidenceWithoutExpiry (assessment : Assessment)
  | unboundEvidence (assessment : Assessment)
  | transitiveFlowViolation (violation : TransitiveFlowViolation)
  | protocolViolation (violation : ProtocolViolation)
  | unverifiedAttestation (assessment : Assessment)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

def coverageCheck (metric : CoverageMetric) (required actual : Nat) :
    List PolicyViolation :=
  if actual < required then
    [.coverageShortfall ⟨metric, required, actual⟩]
  else []

def architectureCoverageViolations (P : PolicyProfile) (A : Architecture) :
    List PolicyViolation :=
  coverageCheck .components P.minComponents A.components.length ++
  coverageCheck .goals P.minGoals A.goals.length ++
  coverageCheck .scenarios P.minScenarios A.scenarios.length ++
  coverageCheck .decisions P.minDecisions A.decisions.length

/-- Compute all unwaived policy violations for a profile; kernel violations
live in `architectureValidationProblems` and diagnostics. A waiver applies
when it is unexpired at `A.asOf`, its optional `rule` matches (or is absent),
and its `subject` matches one of the violation's subjects. -/
def policyViolationRule : PolicyViolation → String
  | .ownerNotPrincipal _ => "ownerNotPrincipal"
  | .missingDecisionRecord _ => "missingDecisionRecord"
  | .missingDecisionLink _ => "missingDecisionLink"
  | .expiredWaiver _ => "expiredWaiver"
  | .retiredComponentInUse _ => "retiredComponentInUse"
  | .deprecatedWithoutReplacement _ => "deprecatedWithoutReplacement"
  | .incompleteMigration _ => "incompleteMigration"
  | .crossOwnerReadIssue _ _ _ => "crossOwnerReadIssue"
  | .layerViolation _ => "layerViolation"
  | .dependencyCycle _ => "dependencyCycle"
  | .missingPortContract _ => "missingPortContract"
  | .incompatiblePortContract _ => "incompatiblePortContract"
  | .replicaDeficit _ => "replicaDeficit"
  | .separationViolation _ => "separationViolation"
  | .unitMissingEnvironment _ => "unitMissingEnvironment"
  | .unitMissingFailureDomain _ => "unitMissingFailureDomain"
  | .productionEnvironmentWithoutFailureDomain _ => "productionEnvironmentWithoutFailureDomain"
  | .dataAccessViolation _ => "dataAccessViolation"
  | .unauthorizedCrossZone _ => "unauthorizedCrossZone"
  | .thresholdIssue _ => "thresholdIssue"
  | .selfConnector _ => "selfConnector"
  | .coverageShortfall _ => "coverageShortfall"
  | .evidenceWithoutExpiry _ => "evidenceWithoutExpiry"
  | .unboundEvidence _ => "unboundEvidence"
  | .transitiveFlowViolation _ => "transitiveFlowViolation"
  | .protocolViolation _ => "protocolViolation"
  | .unverifiedAttestation _ => "unverifiedAttestation"

def coverageMetricName : CoverageMetric → String
  | .components => "components"
  | .goals => "goals"
  | .scenarios => "scenarios"
  | .decisions => "decisions"
  | .componentZones => "componentZones"
  | .componentClearances => "componentClearances"
  | .storeClassifications => "storeClassifications"
  | .scenarioThresholds => "scenarioThresholds"
  | .modules => "modules"
  | .lifecycle => "lifecycle"
  | .replicaPolicies => "replicaPolicies"

def thresholdIssueSubjects : ThresholdIssue → List Id
  | .missingObservation s => [s]
  | .missingMeasuredValue s => [s]
  | .missingMeasuredUnit s u => [s, u]
  | .unitMismatch s expected actual => [s, expected, actual]
  | .thresholdViolation s _ => [s]

def policyViolationSubjects : PolicyViolation → List Id
  | .ownerNotPrincipal entry => [entry.subject, entry.owner]
  | .missingDecisionRecord d => [d]
  | .missingDecisionLink d => [d]
  | .expiredWaiver w => [w]
  | .retiredComponentInUse c => [c]
  | .deprecatedWithoutReplacement c => [c]
  | .incompleteMigration m => [m]
  | .crossOwnerReadIssue reader store owner => [reader, store, owner]
  | .layerViolation dep => [dep.source, dep.target]
  | .dependencyCycle m => [m]
  | .missingPortContract c => [c]
  | .incompatiblePortContract c => [c]
  | .replicaDeficit c => [c]
  | .separationViolation req => [req.first, req.second]
  | .unitMissingEnvironment u => [u]
  | .unitMissingFailureDomain u => [u]
  | .productionEnvironmentWithoutFailureDomain e => [e]
  | .dataAccessViolation v => [v.component, v.store]
  | .unauthorizedCrossZone c => [c]
  | .thresholdIssue issue => thresholdIssueSubjects issue
  | .selfConnector c => [c]
  | .coverageShortfall s => [coverageMetricName s.metric]
  | .evidenceWithoutExpiry a => [a.scenario, a.source]
  | .unboundEvidence a => [a.scenario, a.source]
  | .transitiveFlowViolation v => [v.store, v.sinkComponent]
  | .protocolViolation p => match p with
    | .nonIdempotentAtLeastOnce c => [c]
    | .invalidCompensationDirection c comp => [c, comp]
    | .syncDeadlockCycle comp => [comp]
  | .unverifiedAttestation a => [a.scenario, a.source]

def waiverApplies (A : Architecture) (w : Waiver) (v : PolicyViolation) : Bool :=
  w.expiresAt >= A.asOf &&
    (match w.rule with
     | none => true
     | some r => r == policyViolationRule v) &&
    (policyViolationSubjects v).contains w.subject

/-- Cross-owner read findings rendered as policy violations. -/
def crossOwnerReadPolicyProblems (A : Architecture) : List PolicyViolation :=
  (crossOwnerReads A).filterMap (fun i =>
    match i with
    | .crossOwnerRead r s o => some (.crossOwnerReadIssue r s o)
    | _ => none)

def rawPolicyViolationLists (P : PolicyProfile) (A : Architecture) :
    List (List PolicyViolation) :=
  [ (if P.requireOwnerPrincipals then
        (ownerPrincipalViolations A).map .ownerNotPrincipal else [])
  , (if P.requireDecisionRecords then
        (missingDecisionRecords A).map .missingDecisionRecord else [])
  , (if P.requireDecisionLinks then
        (missingDecisionLinks A).map .missingDecisionLink else [])
  , (if P.requireNoCrossOwnerReads then
        crossOwnerReadPolicyProblems A else [])
  , (if P.rejectExpiredWaivers then
        (expiredWaivers A).map .expiredWaiver else [])
  , (if P.rejectRetiredInUse then
        (retiredComponentsInUse A).map .retiredComponentInUse else [])
  , (if P.rejectDeprecatedWithoutReplacement then
        (deprecatedWithoutReplacement A).map .deprecatedWithoutReplacement else [])
  , (if P.rejectIncompleteMigrations then
        (incompleteMigrations A).map .incompleteMigration else [])
  , (if P.requireModulePolicy then
        (layerViolations A).map .layerViolation else [])
  , (if P.requireModulePolicy then
        (cyclicModules A).map .dependencyCycle else [])
  , (if P.forbidSelfConnectors then
        (selfConnectors A).map .selfConnector else [])
  , (if P.requireConnectorContracts then
        (missingContractConnectors A).map .missingPortContract else [])
  , (if P.requireConnectorContracts then
        (incompatibleContractConnectors A).map .incompatiblePortContract else [])
  , (if P.requireDeploymentDomains then
        (replicaDeficits A).map .replicaDeficit else [])
  , (if P.requireDeploymentDomains then
        (separationViolations A).map .separationViolation else [])
  , (if P.requireDeploymentDomains then
        (unitsMissingEnvironment A).map .unitMissingEnvironment else [])
  , (if P.requireDeploymentDomains then
        (unitsMissingFailureDomain A).map .unitMissingFailureDomain else [])
  , (if P.requireDeploymentDomains then
        (productionEnvironmentIssues A).map .productionEnvironmentWithoutFailureDomain else [])
  , (if P.requireSecurityPolicy then
        (dataAccessViolations A).map .dataAccessViolation else [])
  , (if P.requireSecurityPolicy then
        (unauthorizedCrossZoneConnectors A).map .unauthorizedCrossZone else [])
  , (if P.requireQuantitativeTargets then
        (quantitativeIssues A).map .thresholdIssue else [])
  , (if P.requireQuantitativeTargets then
        coverageCheck .scenarioThresholds A.scenarios.length
          A.scenarioThresholds.length else [])
  , (if P.requireDeploymentDomains then
        coverageCheck .replicaPolicies A.components.length
          A.replicaPolicies.length else [])
  , (if P.requireSecurityPolicy then
        coverageCheck .componentZones A.components.length
          A.componentZones.length else [])
  , (if P.requireSecurityPolicy then
        coverageCheck .componentClearances A.components.length
          A.componentClearances.length else [])
  , (if P.requireSecurityPolicy then
        coverageCheck .storeClassifications A.stores.length
          A.dataClassifications.length else [])
  , (if P.requireModuleCoverage then
        coverageCheck .modules 1 A.modules.length else [])
  , (if P.requireLifecycleCoverage then
        coverageCheck .lifecycle A.components.length A.lifecycle.length else [])
  , (if P.requireEvidenceExpiry then
        (A.assessments.filter (fun a => a.expiresAt.isNone)).map
          .evidenceWithoutExpiry else [])
  , (if P.requireEvidenceBinding then
        (A.assessments.filter (fun a =>
          a.artifactDigest.isNone || a.commit.isNone || a.issuer.isNone)).map
          .unboundEvidence else [])
  , (if P.requireInformationFlow then
        (transitiveFlowViolations A).map .transitiveFlowViolation else [])
  , (if P.requireProtocolSafety then
        (protocolViolations A).map .protocolViolation else [])
  , (if P.requireCryptographicAttestation then
        (unverifiedAttestationAssessments A).map .unverifiedAttestation else [])
  , coverageCheck .components P.minComponents A.components.length
  , coverageCheck .goals P.minGoals A.goals.length
  , coverageCheck .scenarios P.minScenarios A.scenarios.length
  , coverageCheck .decisions P.minDecisions A.decisions.length
  ]

def rawPolicyViolations (P : PolicyProfile) (A : Architecture) : List PolicyViolation :=
  (rawPolicyViolationLists P A).flatten

/-- Policy violations after applying active waivers. -/
def policyViolations (P : PolicyProfile) (A : Architecture) : List PolicyViolation :=
  (rawPolicyViolations P A).filter (fun v =>
    !(A.waivers.any (fun w => waiverApplies A w v)))

/-- Policy violations suppressed by active waivers. -/
def waivedPolicyViolations (P : PolicyProfile) (A : Architecture) : List PolicyViolation :=
  (rawPolicyViolations P A).filter (fun v =>
    A.waivers.any (fun w => waiverApplies A w v))

def problemListOk {α : Type} (xs : List α) : Bool := xs.isEmpty

theorem problemListOk_eq_true_iff {α : Type} (xs : List α) :
    problemListOk xs = true ↔ xs = [] := by
  simp [problemListOk]

/-- Human-readable architecture gate report with explicit layer outputs. -/
structure ArchitectureGateReport where
  profile : PolicyProfile
  architectureValid : Bool
  kernelOk : Bool
  aligned : Bool
  archOk : Bool
  validationProblems : List ValidationProblem
  diagnosticIssues : List Issue
  invalidAssessments : List Assessment
  policyViolations : List PolicyViolation
  waivedPolicyViolations : List PolicyViolation
  accepted : Bool
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

def gateReport (P : PolicyProfile) (A : Architecture) : ArchitectureGateReport :=
  let problems := architectureValidationProblems A
  let pvs := policyViolations P A
  let waived := waivedPolicyViolations P A
  { profile := P
    architectureValid := problemListOk problems
    kernelOk := kernelOk A
    aligned := allGoalsSatisfied A
    archOk := archOk A
    validationProblems := problems
    diagnosticIssues := diagnosticIssues A
    invalidAssessments := invalidAssessments A
    policyViolations := pvs
    waivedPolicyViolations := waived
    accepted := problemListOk problems && archOk A && problemListOk pvs }

theorem gateReport_accepted_iff (P : PolicyProfile) (A : Architecture) :
    (gateReport P A).accepted = true ↔
      architectureValid A = true ∧ archOk A = true ∧
        policyViolations P A = [] := by
  simp [gateReport, architectureValid, problemListOk, and_assoc]

def variantCoverageProblems (P : PolicyProfile) (S : TradeStudy) :
    List TradeStudyProblem :=
  if P.requireOptionVariants then
    if S.variants.isEmpty then
      (S.options.map DesignOption.id).map .missingVariant
    else []
  else []

/-- Gate report for a trade study, including weighted robustness outputs and
optional architecture-variant coverage. -/
structure TradeStudyGateReport where
  profile : PolicyProfile
  problems : List TradeStudyProblem
  wellFormed : Bool
  report : TradeReport
  weightedFrontier : List Id
  weightedChosenDominatedBy : List Id
  accepted : Bool
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

def optionCoverageProblems (P : PolicyProfile) (S : TradeStudy) :
    List TradeStudyProblem :=
  if S.options.length < P.minTradeOptions then
    [.optionCoverageShortfall P.minTradeOptions S.options.length]
  else []

def tradeStudyPolicyProblems (P : PolicyProfile) (S : TradeStudy) :
    List TradeStudyProblem :=
  variantCoverageProblems P S ++ optionCoverageProblems P S

def tradeStudyGateReport (P : PolicyProfile) (S : TradeStudy) :
    TradeStudyGateReport :=
  let problems := tradeStudyProblems S ++ tradeStudyPolicyProblems P S
  { profile := P
    problems := problems
    wellFormed := problemListOk problems
    report := analyzeTradeStudy S
    weightedFrontier := weightedFrontier S
    weightedChosenDominatedBy := weightedChosenDominatedBy S
    accepted := problemListOk problems }

theorem variantCoverageProblems_nil_iff (P : PolicyProfile) (S : TradeStudy) :
    variantCoverageProblems P S = [] ↔
      (P.requireOptionVariants = true → S.options ≠ [] → S.variants ≠ []) := by
  unfold variantCoverageProblems
  by_cases hreq : P.requireOptionVariants = true
  · by_cases hv : S.variants = []
    · simp [hreq, hv]
    · simp [hreq, hv]
  · have hfalse : P.requireOptionVariants = false := by
      cases hp : P.requireOptionVariants <;> simp_all
    simp [hfalse]

theorem tradeStudyGateReport_accepted_iff (P : PolicyProfile) (S : TradeStudy) :
    (tradeStudyGateReport P S).accepted = true ↔
      tradeStudyProblems S = [] ∧ tradeStudyPolicyProblems P S = [] := by
  unfold tradeStudyGateReport
  rw [problemListOk_eq_true_iff, List.append_eq_nil_iff]

end Architecture
