import Std
import Lean.Data.Json
import Architecture.Kernel.Syntax
import Architecture.Semantics.Security
import Architecture.Semantics.Deployment
import Architecture.Semantics.Contracts
import Architecture.Semantics.Policy
import Architecture.Kernel.Witness

/-!
# Downward architecture compiler (code generation)

Pure, total emitters that compile a validated `Architecture` downward into
real, immediately usable artifacts:

* Kubernetes `NetworkPolicy` / `Deployment` manifests
* PostgreSQL store-sovereignty RBAC scripts
* TypeScript port interfaces and an import-boundary manifest
* Rust workspace manifests and port traits
* OpenAPI 3.1.0 stubs for provided ports
* An executable fitness-function harness spec

Every emitter is a pure function of the architecture model: the emitted
artifacts are a deterministic compilation of the relational model, so a
diff in an artifact is always traceable to a declared model change.
-/

namespace Architecture.Codegen

open Lean

/-! ## Emitted artifacts and emit targets -/

/-- One generated file: a path relative to the generated tree and its content. -/
structure EmittedArtifact where
  relativePath : String
  content : String
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Which downward target to compile the architecture into. -/
inductive EmitTarget where
  | k8s
  | sql
  | typescript
  | rust
  | openapi
  | tests
  | all
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-! ## Small pure string utilities -/

/-- Join lines with newlines, without a trailing newline. -/
def joinLines : List String → String
  | [] => ""
  | [l] => l
  | l :: ls => l ++ "\n" ++ joinLines ls

/-- Join blocks with an explicit separator. -/
def joinWith (sep : String) : List String → String
  | [] => ""
  | [l] => l
  | l :: ls => l ++ sep ++ joinWith sep ls

/-- Map an architecture id to a safe identifier character set. -/
def sanitizeIdent (s : String) : String :=
  s.map (fun c => if c.isAlphanum then c else '_')

/-- Uppercase the first character of a string. -/
def upperFirst (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: cs => String.ofList (c.toUpper :: cs)

/-! ## JSON helpers -/

/-- A JSON array of strings. -/
def jsonStrArray (xs : List String) : Json :=
  Json.arr (xs.map Json.str).toArray

/-- An optional string as JSON (`null` when absent). -/
def jsonOptionStr : Option String → Json
  | some s => Json.str s
  | none => Json.null

/-! ## Model lookups used by the emitters -/

/-- Declared owner of component `c`, if any. -/
def ownerOfComponent (A : Architecture) (c : Id) : Option Id :=
  (A.componentOwners.find? (fun o => o.subject == c)).map OwnerOf.owner

/-- Declared owner of store `s`, if any. -/
def ownerOfStore (A : Architecture) (s : Id) : Option Id :=
  (A.storeOwners.find? (fun o => o.subject == s)).map OwnerOf.owner

/-- Replica count for component `c` from its declared replica policy; `1` when
no policy (or a zero policy) is declared. -/
def replicasFor (A : Architecture) (c : Id) : Nat :=
  match A.replicaPolicies.find? (fun r => r.component == c) with
  | some r => if r.minReplicas = 0 then 1 else r.minReplicas
  | none => 1

/-- The declared deploy artifact of component `c`, if any. -/
def componentArtifactFor (A : Architecture) (c : Id) : Option ComponentArtifact :=
  A.componentArtifacts.find? (fun a => a.component == c)

/-- Container image reference (with digest when declared) for component `c`. -/
def containerImageOf (A : Architecture) (c : Id) : String :=
  match componentArtifactFor A c with
  | some a =>
      let base := "registry.architecture.local/" ++ c ++ ":v" ++ toString a.version
      match a.digest with
      | some d => base ++ "@" ++ d
      | none => base
  | none => "registry.architecture.local/" ++ c ++ ":latest"

/-- All ports owned by component `c`, in declaration order. -/
def portsOf (A : Architecture) (c : Id) : List Port :=
  A.ports.filter (fun p => p.owner == c)

/-- Provided ports owned by component `c`. -/
def providedPortsOf (A : Architecture) (c : Id) : List Port :=
  A.ports.filter (fun p => p.owner == c && p.direction == .provided)

/-- Required ports owned by component `c`. -/
def requiredPortsOf (A : Architecture) (c : Id) : List Port :=
  A.ports.filter (fun p => p.owner == c && p.direction == .required)

/-- Declared connectors whose *server* endpoint port is owned by `c`
(inbound calls): these are exactly the allowed ingress paths. -/
def connectorsIngress (A : Architecture) (c : Id) : List Connector :=
  A.connectors.filter (fun k => connectorServerComponent A k == some c)

/-- Declared connectors whose *client* endpoint port is owned by `c`
(outbound calls): these are exactly the allowed egress paths. -/
def connectorsEgress (A : Architecture) (c : Id) : List Connector :=
  A.connectors.filter (fun k => connectorClientComponent A k == some c)

/-- Separation peers of component `c` declared by separation requirements. -/
def separationPeersOf (A : Architecture) (c : Id) : List (Id × SeparationKind) :=
  (A.separationRequirements.filterMap (fun r =>
    if r.first == c then some (r.second, r.kind)
    else if r.second == c then some (r.first, r.kind)
    else none)).eraseDups

/-- Rank of layer `l`, if declared. -/
def layerRankOf (A : Architecture) (l : Id) : Option Nat :=
  (A.layers.find? (fun x => x.id == l)).map Layer.rank

/-- Layer assigned to module `m`, if declared. -/
def layerOfModule (A : Architecture) (m : Id) : Option Id :=
  (A.moduleLayers.find? (fun x => x.module_ == m)).map ModuleLayer.layer

/-- Modules that module `m` may import: modules assigned to layers with a rank
no higher than the rank of `m`'s own layer (higher rank may depend on lower
rank). Modules without a declared layer may import nothing. -/
def modulesMayImport (A : Architecture) (m : Module) : List Id :=
  match layerOfModule A m.id with
  | none => []
  | some layer =>
      match layerRankOf A layer with
      | none => []
      | some rank =>
          (A.modules.filter (fun m2 =>
            match layerOfModule A m2.id with
            | none => false
            | some l2 =>
                match layerRankOf A l2 with
                | some r2 => r2 <= rank && m2.id != m.id
                | none => false)).map Module.id

/-! ## Kubernetes: network policies -/

/-- Gateway-approval annotation for a connector touching a component. -/
def k8sGatewayAnnotation (A : Architecture) (k : Connector) : String :=
  s!"    architecture.io/connector-{k.id}-gateway-approved: \"{gatewayApproved A k.id}\""

/-- Ingress rule allowing exactly the client component of one declared
connector. -/
def k8sIngressRuleLines (A : Architecture) (k : Connector) : List String :=
  match connectorClientComponent A k with
  | none => []
  | some client =>
      [ "    - from:"
      , "        - podSelector:"
      , "            matchLabels:"
      , s!"              app: {client}" ]

/-- Egress rule allowing exactly the server component of one declared
connector. -/
def k8sEgressRuleLines (A : Architecture) (k : Connector) : List String :=
  match connectorServerComponent A k with
  | none => []
  | some server =>
      [ "    - to:"
      , "        - podSelector:"
      , "            matchLabels:"
      , s!"              app: {server}" ]

/-- One default-deny `NetworkPolicy` per component, opened only along declared
connectors, with trust-zone and gateway annotations. -/
def k8sNetworkPolicyDoc (A : Architecture) (c : Id) : String :=
  let ingressConns := connectorsIngress A c
  let egressConns := connectorsEgress A c
  let annotationLines : List String :=
    (match ownerOfComponent A c with
      | some o => [s!"    architecture.io/owner: {o}"]
      | none => []) ++
    (match zoneOfComponent A c with
      | some z => [s!"    architecture.io/trust-zone: {z}"]
      | none => []) ++
    (ingressConns ++ egressConns).map (k8sGatewayAnnotation A)
  let annotationBlock : List String :=
    match annotationLines with
    | [] => []
    | _ => "  annotations:" :: annotationLines
  let ingressBlock : List String :=
    match ingressConns.flatMap (k8sIngressRuleLines A) with
    | [] => ["  ingress: []"]
    | rules => "  ingress:" :: rules
  let egressBlock : List String :=
    match egressConns.flatMap (k8sEgressRuleLines A) with
    | [] => ["  egress: []"]
    | rules => "  egress:" :: rules
  joinLines (
    [ "apiVersion: networking.k8s.io/v1"
    , "kind: NetworkPolicy"
    , "metadata:"
    , s!"  name: default-deny-{c}"
    , "  labels:"
    , s!"    app: {c}" ] ++ annotationBlock ++
    [ "spec:"
    , "  podSelector:"
    , "    matchLabels:"
    , s!"      app: {c}"
    , "  policyTypes:"
    , "    - Ingress"
    , "    - Egress" ] ++ ingressBlock ++ egressBlock)

/-! ## Kubernetes: deployments -/

/-- Topology spread constraints for components asked to span more than one
replica. -/
def k8sTopologySpreadLines (A : Architecture) (c : Id) : List String :=
  if replicasFor A c > 1 then
    [ "      topologySpreadConstraints:"
    , "        - maxSkew: 1"
    , "          topologyKey: topology.kubernetes.io/zone"
    , "          whenUnsatisfiable: DoNotSchedule"
    , "          labelSelector:"
    , "            matchLabels:"
    , s!"              app: {c}" ]
  else []

/-- Pod anti-affinity rules derived from declared separation requirements. -/
def k8sAntiAffinityLines (A : Architecture) (c : Id) : List String :=
  match separationPeersOf A c with
  | [] => []
  | peers =>
      ["      affinity:", "        podAntiAffinity:",
        "          requiredDuringSchedulingIgnoredDuringExecution:"] ++
      peers.flatMap (fun peer =>
        let key : String :=
          match peer.2 with
          | .differentUnits => "kubernetes.io/hostname"
          | .differentDomains => "topology.kubernetes.io/zone"
        [ "            - labelSelector:"
        , "                matchLabels:"
        , s!"                  app: {peer.1}"
        , s!"              topologyKey: {key}" ])

/-- One `Deployment` per component: replica count from replica policies,
topology spread for multi-replica components, anti-affinity from separation
requirements, and image + digest from declared component artifacts. -/
def k8sDeploymentDoc (A : Architecture) (c : Id) : String :=
  let labelLines : List String :=
    [ s!"    app: {c}" ] ++
    (match ownerOfComponent A c with
      | some o => [s!"    architecture.io/owner: {o}"]
      | none => [])
  let annotationLines : List String :=
    (match zoneOfComponent A c with
      | some z => [s!"    architecture.io/trust-zone: {z}"]
      | none => []) ++
    (match componentArtifactFor A c with
      | some a => [s!"    architecture.io/artifact-version: v{a.version}"]
      | none => [])
  let annotationBlock : List String :=
    match annotationLines with
    | [] => []
    | _ => "  annotations:" :: annotationLines
  joinLines (
    [ "apiVersion: apps/v1"
    , "kind: Deployment"
    , "metadata:"
    , s!"  name: {c}"
    , "  labels:" ] ++ labelLines ++ annotationBlock ++
    [ "spec:"
    , s!"  replicas: {replicasFor A c}"
    , "  selector:"
    , "    matchLabels:"
    , s!"      app: {c}"
    , "  template:"
    , "    metadata:"
    , "      labels:"
    , s!"        app: {c}"
    , "    spec:" ] ++
    k8sTopologySpreadLines A c ++
    k8sAntiAffinityLines A c ++
    [ "      containers:"
    , s!"        - name: {c}"
    , s!"          image: {containerImageOf A c}"
    , "          imagePullPolicy: IfNotPresent" ])

/-- Compile the architecture into Kubernetes manifests. -/
def emitK8s (A : Architecture) : List EmittedArtifact :=
  [ ⟨"k8s/network-policies.yaml"
    , joinWith "\n---\n" (A.components.map (k8sNetworkPolicyDoc A))⟩
  , ⟨"k8s/deployments.yaml"
    , joinWith "\n---\n" (A.components.map (k8sDeploymentDoc A))⟩ ]

/-! ## SQL: store sovereignty at the RBAC level -/

/-- Declared readers of store `s` that are not the declared store owner. -/
def nonOwnerReadersOf (A : Architecture) (s : Id) : List Id :=
  (((A.reads.filter (fun r => r.store == s)).map ReadAccess.reader).eraseDups).filter
    (fun r => match ownerOfStore A s with | some o => r != o | none => true)

/-- Declared writers of store `s` that are not the declared store owner. -/
def nonOwnerWritersOf (A : Architecture) (s : Id) : List Id :=
  (((A.writes.filter (fun w => w.store == s)).map WriteAccess.writer).eraseDups).filter
    (fun w => match ownerOfStore A s with | some o => w != o | none => true)

/-- RBAC statements enforcing store sovereignty for one store. -/
def emitSqlStoreLines (A : Architecture) (s : Id) : List String :=
  match ownerOfStore A s with
  | none =>
      [ s!"-- Store \"{s}\": no declared owner; default-deny applies (no grants issued)." ]
  | some owner =>
      let readerGrants :=
        (nonOwnerReadersOf A s).map (fun r =>
          s!"GRANT SELECT ON TABLE \"{s}\" TO \"{r}\"; -- declared non-owner read")
      let writerNotes :=
        (nonOwnerWritersOf A s).map (fun w =>
          s!"-- NOTE: declared writer \"{w}\" is not the owner of \"{s}\"; no write grant issued.")
      [ s!"-- Store \"{s}\" | declared owner: \"{owner}\""
      , s!"REVOKE ALL PRIVILEGES ON TABLE \"{s}\" FROM PUBLIC;"
      , s!"GRANT SELECT, INSERT, UPDATE, DELETE ON TABLE \"{s}\" TO \"{owner}\";" ] ++
      writerNotes ++ readerGrants

/-- Compile the architecture into a store-sovereignty RBAC script. -/
def emitSql (A : Architecture) : List EmittedArtifact :=
  let header : List String :=
    [ "-- Generated by architecture-emit (store sovereignty enforcement)."
    , "-- Default-deny at the RBAC level: PUBLIC holds no write privileges."
    , ""
    , "BEGIN;"
    , ""
    , "REVOKE INSERT, UPDATE, DELETE, TRUNCATE ON ALL TABLES IN SCHEMA public FROM PUBLIC;"
    , "" ] ++
    (A.components.map (fun c => s!"CREATE ROLE \"{c}\" NOLOGIN;")) ++
    (A.components.map (fun c => s!"GRANT USAGE ON SCHEMA public TO \"{c}\";")) ++
    [ "" ]
  let body : List String :=
    match (A.stores.map (fun st => st.id) |>.map (emitSqlStoreLines A)) with
    | [] => ["-- No data stores declared."]
    | blocks => (blocks.flatMap id) ++ [""]
  let footer : List String := [ "COMMIT;" ]
  [ ⟨"sql/store-sovereignty.sql", joinLines (header ++ body ++ footer)⟩ ]

/-! ## TypeScript: ports and boundary manifest -/

/-- TypeScript block for one port: id constant, optional contract constants,
and a typed interface. -/
def tsPortBlock (A : Architecture) (p : Port) : List String :=
  let sym : String := (sanitizeIdent p.id).toUpper
  let iface : String := "I" ++ upperFirst (sanitizeIdent p.id)
  let dirStr : String :=
    match p.direction with
    | .provided => "provided"
    | .required => "required"
  [ ""
  , s!"// {dirStr} port \"{p.id}\""
  , s!"export const PORT_{sym}_ID = \"{p.id}\";" ] ++
  (match portContractFor A p.id with
    | some contract =>
        [ s!"export const PORT_{sym}_CONTRACT_NAME = \"{contract.name}\";"
        , s!"export const PORT_{sym}_VERSION = \"{contract.major}.{contract.minor}.0\";" ]
    | none => []) ++
  [ "export interface " ++ iface ++ " {"
  , s!"  readonly portId: \"{p.id}\";"
  , s!"  readonly direction: \"{dirStr}\";"
  , "}" ]

/-- The typed port surface of one component. -/
def tsComponentFile (A : Architecture) (c : Id) : String :=
  let header : List String :=
    [ "// Generated by architecture-emit from the verified architecture model."
    , s!"// Component: {c}" ] ++
    (match ownerOfComponent A c with
      | some o => [s!"// Owner: {o}"]
      | none => [])
  let providedIface : List String :=
    "export interface ProvidedPorts {" ::
      ((providedPortsOf A c).map (fun p =>
        s!"  readonly {sanitizeIdent p.id}: I{upperFirst (sanitizeIdent p.id)};") ++ ["}"])
  let requiredIface : List String :=
    "export interface RequiredPorts {" ::
      ((requiredPortsOf A c).map (fun p =>
        s!"  readonly {sanitizeIdent p.id}: I{upperFirst (sanitizeIdent p.id)};") ++ ["}"])
  joinLines (header ++ (portsOf A c).flatMap (tsPortBlock A) ++
    [""] ++ providedIface ++ [""] ++ requiredIface)

/-- Machine-readable module/layer boundary manifest for ESLint /
import-boundary enforcement. -/
def tsBoundariesJson (A : Architecture) : Json :=
  Json.mkObj
    [ ("generatedBy", Json.str "architecture-emit")
    , ("modelVersion", Json.num A.modelVersion)
    , ("description", Json.str "Module and layer boundary manifest for import-boundary enforcement.")
    , ("layerDirection", Json.str "higher-rank-may-import-lower-rank")
    , ("layers", Json.arr
        ((A.layers.map (fun l => Json.mkObj
            [ ("id", Json.str l.id)
            , ("rank", Json.num l.rank) ])).toArray))
    , ("modules", Json.arr
        ((A.modules.map (fun m => Json.mkObj
            [ ("id", Json.str m.id)
            , ("layer", jsonOptionStr (layerOfModule A m.id))
            , ("mayImport", jsonStrArray (modulesMayImport A m)) ])).toArray))
    , ("moduleDependencies", Json.arr
        ((A.moduleDependencies.map (fun d => Json.mkObj
            [ ("from", Json.str d.source)
            , ("to", Json.str d.target) ])).toArray))
    , ("components", Json.arr
        ((A.components.map (fun c => Json.mkObj
            [ ("id", Json.str c)
            , ("owner", jsonOptionStr (ownerOfComponent A c)) ])).toArray))
    , ("rules", Json.mkObj
        [ ("enforce", Json.str "import-boundaries")
        , ("allowSameLayerImports", Json.bool true) ]) ]

/-- Compile the architecture into TypeScript port files and a boundary
manifest. -/
def emitTypeScript (A : Architecture) : List EmittedArtifact :=
  (A.components.map (fun c =>
    ⟨s!"typescript/ports/{c}.ts", tsComponentFile A c⟩) ++
  [ ⟨"typescript/architecture-boundaries.json"
    , (tsBoundariesJson A).compress⟩ ])

/-! ## Rust: workspace and port traits -/

/-- Workspace manifest with one member crate per component. -/
def rustWorkspaceToml (A : Architecture) : String :=
  let memberLines := A.components.map (fun c => s!"  \"crates/{c}\",")
  joinLines (
    [ "# Generated by architecture-emit."
    , "[workspace]"
    , "resolver = \"2\""
    , "members = [" ] ++ memberLines ++
    [ "]"
    , ""
    , "[workspace.package]"
    , "version = \"1.0.0\""
    , "edition = \"2021\"" ])

/-- Per-crate manifest. -/
def rustCrateToml (c : Id) : String :=
  joinLines
    [ "# Generated by architecture-emit."
    , "[package]"
    , s!"name = \"{c}\""
    , "version.workspace = true"
    , "edition.workspace = true"
    , ""
    , "[lib]"
    , "path = \"src/lib.rs\"" ]

/-- Per-crate library root. -/
def rustLibRs (_c : Id) : String :=
  "// Generated by architecture-emit.\npub mod ports;\n"

/-- Rust block for one port: port-id constant, optional contract constants,
and a trait with the port id accessor. -/
def rustPortBlock (A : Architecture) (p : Port) : List String :=
  let sym : String := (sanitizeIdent p.id).toUpper
  let traitName : String := upperFirst (sanitizeIdent p.id)
  let dirStr : String :=
    match p.direction with
    | .provided => "Provided"
    | .required => "Required"
  [ ""
  , s!"pub const PORT_{sym}: &str = \"{p.id}\";" ] ++
  (match portContractFor A p.id with
    | some contract =>
        [ s!"pub const PORT_{sym}_CONTRACT_NAME: &str = \"{contract.name}\";"
        , s!"pub const PORT_{sym}_VERSION_MAJOR: u32 = {contract.major};"
        , s!"pub const PORT_{sym}_VERSION_MINOR: u32 = {contract.minor};" ]
    | none => []) ++
  [ s!"/// {dirStr} port `{p.id}` of component `{p.owner}`."
  , "pub trait " ++ traitName ++ " {"
  , "    fn port_id(&self) -> &'static str {"
  , "        PORT_" ++ sym
  , "    }"
  , "}" ]

/-- The port traits of one component. -/
def rustPortsRs (A : Architecture) (c : Id) : String :=
  let header : List String :=
    [ "// Generated by architecture-emit from the verified architecture model."
    , s!"// Component: {c}" ] ++
    (match ownerOfComponent A c with
      | some o => [s!"// Owner: {o}"]
      | none => [])
  joinLines (header ++ (portsOf A c).flatMap (rustPortBlock A))

/-- Compile the architecture into a Rust workspace with port traits. -/
def emitRust (A : Architecture) : List EmittedArtifact :=
  [ ⟨"rust/Cargo.toml", rustWorkspaceToml A⟩ ] ++
  (A.components.flatMap (fun c =>
    [ ⟨s!"rust/crates/{c}/Cargo.toml", rustCrateToml c⟩
    , ⟨s!"rust/crates/{c}/src/lib.rs", rustLibRs c⟩
    , ⟨s!"rust/crates/{c}/src/ports.rs", rustPortsRs A c⟩ ]))

/-! ## OpenAPI: provided ports -/

/-- Contract version rendered as `<major>.<minor>.0`. -/
def contractVersionString (c : PortContract) : String :=
  s!"{c.major}.{c.minor}.0"

/-- A valid OpenAPI 3.1.0 stub for one provided port, carrying its declared
`PortContract` in `info`. -/
def openApiDocFor (A : Architecture) (p : Port) : Json :=
  let info : List (String × Json) :=
    (match portContractFor A p.id with
    | some contract =>
        [ ("title", Json.str contract.name)
        , ("version", Json.str (contractVersionString contract)) ]
    | none =>
        [ ("title", Json.str p.id)
        , ("version", Json.str "1.0.0") ]) ++
    [ ("x-arch-owner", Json.str p.owner)
    , ("x-arch-port", Json.str p.id) ]
  Json.mkObj
    [ ("openapi", Json.str "3.1.0")
    , ("info", Json.mkObj info)
    , ("paths", Json.mkObj
        [ ("/", Json.mkObj
            [ ("get", Json.mkObj
                [ ("operationId", Json.str (sanitizeIdent p.id))
                , ("summary", Json.str s!"Provided port {p.id} of component {p.owner}")
                , ("responses", Json.mkObj
                    [ ("200", Json.mkObj [ ("description", Json.str "OK") ]) ]) ]) ]) ]) ]

/-- Compile the architecture into one OpenAPI stub per provided port. -/
def emitOpenApi (A : Architecture) : List EmittedArtifact :=
  (A.ports.filter (fun p => p.direction == .provided)).map (fun p =>
    ⟨s!"openapi/{p.id}.json", (openApiDocFor A p).compress⟩)

/-! ## Tests: executable fitness-function harness spec -/

def comparisonToString : Comparison → String
  | .atLeast => "atLeast"
  | .atMost => "atMost"
  | .equal => "equal"

def priorityToString : Priority → String
  | .critical => "critical"
  | .important => "important"
  | .optional => "optional"

def fitnessKindToString : FitnessKind → String
  | .test => "test"
  | .monitor => "monitor"
  | .review => "review"
  | .proof => "proof"
  | .analysis => "analysis"

/-- The declared quantitative threshold of a scenario, if any. -/
def thresholdJsonFor (A : Architecture) (scenario : Id) : Json :=
  match A.scenarioThresholds.find? (fun t => t.scenario == scenario) with
  | some t =>
      Json.mkObj
        [ ("unit", Json.str t.unit)
        , ("op", Json.str (comparisonToString t.op))
        , ("target", Json.num t.target) ]
  | none => Json.null

/-- The expected assessment template for one scenario: every provenance field
that evidence collection must fill. -/
def assessmentTemplateJson (sc : Scenario) : Json :=
  Json.mkObj
    [ ("scenario", Json.str sc.id)
    , ("expected", Json.mkObj
        [ ("verdict", Json.null)
        , ("source", Json.null)
        , ("artifactVersion", Json.null)
        , ("recordedAt", Json.null)
        , ("expiresAt", Json.null)
        , ("observed", Json.null)
        , ("observedUnit", Json.null)
        , ("artifactDigest", Json.null)
        , ("commit", Json.null)
        , ("issuer", Json.null)
        , ("signature", Json.null) ]) ]

/-- Compile the architecture into an executable fitness-function harness spec
listing goals, scenarios, thresholds, fitness functions, and expected
assessment templates. -/
def emitTests (A : Architecture) : List EmittedArtifact :=
  let goals : List Json :=
    A.goals.map (fun g =>
      Json.mkObj
        [ ("id", Json.str g.id)
        , ("priority", Json.str (priorityToString g.priority))
        , ("owner", jsonOptionStr ((A.goalOwners.find? (fun o => o.subject == g.id)).map OwnerOf.owner)) ])
  let scenarios : List Json :=
    A.scenarios.map (fun sc =>
      Json.mkObj
        [ ("id", Json.str sc.id)
        , ("goal", Json.str sc.goal)
        , ("threshold", thresholdJsonFor A sc.id) ])
  let fitnessFunctions : List Json :=
    A.fitnessFunctions.map (fun ff =>
      Json.mkObj
        [ ("id", Json.str ff.id)
        , ("scenario", Json.str ff.scenario)
        , ("kind", Json.str (fitnessKindToString ff.kind))
        , ("executable", Json.bool true) ])
  let assessmentTemplates : List Json :=
    A.scenarios.map assessmentTemplateJson
  let doc : Json :=
    Json.mkObj
      [ ("generatedBy", Json.str "architecture-emit")
      , ("modelVersion", Json.num A.modelVersion)
      , ("goals", Json.arr goals.toArray)
      , ("scenarios", Json.arr scenarios.toArray)
      , ("fitnessFunctions", Json.arr fitnessFunctions.toArray)
      , ("assessmentTemplates", Json.arr assessmentTemplates.toArray) ]
  [ ⟨"tests/fitness-harness.json", doc.compress⟩ ]

/-! ## Dispatch and proof-carrying wrapper -/

/-- Dispatch an architecture to the requested emit target. -/
def emitArtifacts (A : Architecture) (target : EmitTarget) : List EmittedArtifact :=
  match target with
  | .k8s => emitK8s A
  | .sql => emitSql A
  | .typescript => emitTypeScript A
  | .rust => emitRust A
  | .openapi => emitOpenApi A
  | .tests => emitTests A
  | .all =>
      emitK8s A ++ emitSql A ++ emitTypeScript A ++ emitRust A ++
        emitOpenApi A ++ emitTests A

/-- Proof-carrying wrapper: compile a *validated* architecture. The emitted
artifacts are generated from `ca.value`, whose structural validity is
carried by `ca.valid`. -/
def emitChecked (ca : CheckedArchitecture) (target : EmitTarget) : List EmittedArtifact :=
  emitArtifacts ca.value target

end Architecture.Codegen

/-! ## Examples -/

namespace Examples.Codegen

open Architecture Architecture.Codegen

/-- All emitted paths for the base architecture under `.all`. -/
def emitAllPaths : List String :=
  (emitArtifacts baseArchitecture .all).map EmittedArtifact.relativePath

theorem emit_all_k8s_network_policies :
    "k8s/network-policies.yaml" ∈ emitAllPaths := by
  decide

theorem emit_all_sql_store_sovereignty :
    "sql/store-sovereignty.sql" ∈ emitAllPaths := by
  decide

theorem emit_all_fitness_harness :
    "tests/fitness-harness.json" ∈ emitAllPaths := by
  decide

end Examples.Codegen
