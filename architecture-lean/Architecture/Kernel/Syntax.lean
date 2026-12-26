import Std
import Lean.Data.Json

namespace Architecture

open Lean

/-- A stable identifier. IDs are scoped by the kind of entity they name. -/
abbrev Id := String

/-- A relation assigning an owner (a team, role, or accountable actor) to an item. -/
structure OwnerOf where
  subject : Id
  owner : Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Direction of an interface port. -/
inductive PortDir where
  | provided
  | required
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A port is an owned interface point on a component. -/
structure Port where
  id : Id
  owner : Id
  direction : PortDir
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Whether a connector is synchronous (call/response) or asynchronous (message/event). -/
inductive CommMode where
  | sync
  | async
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A connector joins a required port of a client to a provided port of a server. -/
structure Connector where
  id : Id
  client : Id
  server : Id
  mode : CommMode
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure DataStore where
  id : Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure WriteAccess where
  writer : Id
  store : Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure ReadAccess where
  reader : Id
  store : Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure Placement where
  component : Id
  unit : Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive Priority where
  | critical
  | important
  | optional
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure Goal where
  id : Id
  priority : Priority
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A measurable scenario attached to one goal. -/
structure Scenario where
  id : Id
  goal : Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive FitnessKind where
  | test
  | monitor
  | review
  | proof
  | analysis
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A verification mechanism planned for a scenario. -/
structure FitnessFunction where
  id : Id
  scenario : Id
  kind : FitnessKind
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive Verdict where
  | pass
  | fail
  | unknown
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A source of recorded evidence. -/
inductive EvidenceSourceKind where
  | test
  | monitor
  | review
  | proof
  | analysis
  | manual
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure EvidenceSource where
  id : Id
  kind : EvidenceSourceKind
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Observed evidence with provenance, validity window, and optional measured value. -/
structure Assessment where
  scenario : Id
  verdict : Verdict
  source : Id
  artifactVersion : Nat
  recordedAt : Nat
  expiresAt : Option Nat := none
  observed : Option Nat := none
  observedUnit : Option Id := none
  artifactDigest : Option String := none
  commit : Option String := none
  issuer : Option String := none
  signature : Option String := none
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- An architecture decision with an accountable owner. -/
structure Decision where
  id : Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive PrincipalKind where
  | team
  | role
  | person
  | external
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A declared owner/accountability principal. -/
structure Principal where
  id : Id
  kind : PrincipalKind
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive DecisionStatus where
  | proposed
  | accepted
  | superseded
  | rejected
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Rationale and lifecycle metadata for an architecture decision. -/
structure DecisionRecord where
  decision : Id
  status : DecisionStatus
  rationale : String
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive DecisionTargetKind where
  | component
  | goal
  | store
  | module_
  | scenario
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A decision is linked to the architectural element it governs. -/
structure DecisionLink where
  decision : Id
  target : Id
  targetKind : DecisionTargetKind
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A code/organizational module, distinct from runtime components. -/
structure Module where
  id : Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A directed source-to-target module dependency. -/
structure ModuleDependency where
  source : Id
  target : Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- An architectural layer with a rank; higher rank may depend on lower rank. -/
structure Layer where
  id : Id
  rank : Nat
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure ModuleLayer where
  module_ : Id
  layer : Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A versioned contract bound to a port. -/
structure PortContract where
  port : Id
  name : Id
  major : Nat
  minor : Nat
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive EnvironmentKind where
  | development
  | staging
  | production
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure Environment where
  id : Id
  kind : EnvironmentKind
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure EnvironmentUnit where
  unit : Id
  environment : Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive FailureDomainKind where
  | region
  | zone
  | node
  | cluster
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure FailureDomain where
  id : Id
  kind : FailureDomainKind
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure UnitDomain where
  unit : Id
  domain : Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure ComponentReplicaPolicy where
  component : Id
  minReplicas : Nat
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive SeparationKind where
  | differentUnits
  | differentDomains
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure SeparationRequirement where
  first : Id
  second : Id
  kind : SeparationKind
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive DataClassification where
  | publicData
  | internalData
  | confidentialData
  | restrictedData
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

def DataClassification.rank : DataClassification → Nat
  | .publicData => 0
  | .internalData => 1
  | .confidentialData => 2
  | .restrictedData => 3

structure TrustZone where
  id : Id
  trustLevel : Nat
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure ComponentZone where
  component : Id
  zone : Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure StoreClassification where
  store : Id
  classification : DataClassification
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure ComponentClearance where
  component : Id
  clearance : DataClassification
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure ZoneGateway where
  connector : Id
  approved : Bool
  approver : Option Id := none
  expiresAt : Option Nat := none
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive Comparison where
  | atLeast
  | atMost
  | equal
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A quantitative target attached to a scenario. -/
structure ScenarioThreshold where
  scenario : Id
  unit : Id
  op : Comparison
  target : Nat
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive LifecycleState where
  | experimental
  | active
  | deprecated
  | retired
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure LifecycleRecord where
  component : Id
  state : LifecycleState
  since : Nat
  replacedBy : Option Id := none
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive MigrationStatus where
  | planned
  | inProgress
  | complete
  | rolledBack
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure Migration where
  id : Id
  fromComponent : Id
  toComponent : Id
  status : MigrationStatus
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A time-bounded waiver. -/
structure Waiver where
  id : Id
  subject : Id
  owner : Id
  reason : String
  expiresAt : Nat
  rule : Option String := none
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Per-component deployed artifact expectation used by runtime reconciliation. -/
structure ComponentArtifact where
  component : Id
  version : Nat
  digest : Option String := none
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A runtime observation used for model-to-runtime reconciliation. -/
structure RuntimeObservation where
  component : Id
  unit : Id
  artifactVersion : Nat
  environment : Option Id := none
  collectedAt : Option Nat := none
  source : Option Id := none
  digest : Option String := none
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure Declassifier where
  connector : Id
  maxSourceClassification : DataClassification
  targetClassification : DataClassification
  approver : Id
  expiresAt : Nat
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

inductive DeliveryGuarantee where
  | atMostOnce
  | atLeastOnce
  | exactlyOnce
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure ConnectorProtocol where
  connector : Id
  delivery : DeliveryGuarantee
  idempotent : Bool
  ordered : Bool
  compensatingConnector : Option Id := none
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

structure Attester where
  id : Id
  publicKey : String
  algorithm : String
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A finite architecture description: the relational carrier of the kernel theory,
with typed modules, deployment domains, security, evidence provenance,
governance, quantitative thresholds, and evolution metadata. -/
structure Architecture where
  components : List Id := []
  componentOwners : List OwnerOf := []
  ports : List Port := []
  connectors : List Connector := []
  stores : List DataStore := []
  storeOwners : List OwnerOf := []
  writes : List WriteAccess := []
  reads : List ReadAccess := []
  deploymentUnits : List Id := []
  placements : List Placement := []
  componentArtifacts : List ComponentArtifact := []
  goals : List Goal := []
  goalOwners : List OwnerOf := []
  scenarios : List Scenario := []
  fitnessFunctions : List FitnessFunction := []
  assessments : List Assessment := []
  decisions : List Decision := []
  decisionOwners : List OwnerOf := []
  -- Additional relational layers (default empty).
  principals : List Principal := []
  modules : List Module := []
  moduleDependencies : List ModuleDependency := []
  layers : List Layer := []
  moduleLayers : List ModuleLayer := []
  portContracts : List PortContract := []
  environments : List Environment := []
  environmentUnits : List EnvironmentUnit := []
  failureDomains : List FailureDomain := []
  unitDomains : List UnitDomain := []
  replicaPolicies : List ComponentReplicaPolicy := []
  separationRequirements : List SeparationRequirement := []
  trustZones : List TrustZone := []
  componentZones : List ComponentZone := []
  dataClassifications : List StoreClassification := []
  componentClearances : List ComponentClearance := []
  zoneGateways : List ZoneGateway := []
  scenarioThresholds : List ScenarioThreshold := []
  evidenceSources : List EvidenceSource := []
  modelVersion : Nat := 0
  asOf : Nat := 0
  decisionRecords : List DecisionRecord := []
  decisionLinks : List DecisionLink := []
  lifecycle : List LifecycleRecord := []
  migrations : List Migration := []
  waivers : List Waiver := []
  declassifiers : List Declassifier := []
  connectorProtocols : List ConnectorProtocol := []
  attesters : List Attester := []
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

end Architecture
