import Std
import Lean.Data.Json
import Architecture.Semantics.Policy
import Architecture.Semantics.Runtime

namespace Architecture.IO

open Lean

/-- Recursively fill missing object fields from `defaultValue`. Non-object
values are taken from `userValue`. Fuel bounds recursion for termination. -/
def mergeJsonFuel : Nat → Json → Json → Json
  | 0, _, userValue => userValue
  | fuel + 1, Json.obj defaultMap, Json.obj userMap =>
      let defaults := defaultMap.toList
      let users := userMap.toList
      let merged := users.map (fun entry =>
        match defaults.find? (fun d => d.1 == entry.1) with
        | some (_, defaultValue) =>
            (entry.1, mergeJsonFuel fuel defaultValue entry.2)
        | none => entry)
      let missing := defaults.filter (fun d =>
        !(users.any (fun u => u.1 == d.1)))
      Json.mkObj (merged ++ missing)
  | _ + 1, _, userValue => userValue

/-- Only schema-optional fields are defaulted for Assessment elements. Required
fields (`scenario`, `verdict`, `source`, `artifactVersion`, `recordedAt`) must be
present in input JSON and are never filled with placeholders. -/
def defaultAssessmentJson : Json :=
  Json.mkObj
    [ ("expiresAt", Json.null)
    , ("observed", Json.null)
    , ("observedUnit", Json.null)
    , ("artifactDigest", Json.null)
    , ("commit", Json.null)
    , ("issuer", Json.null)
    , ("signature", Json.null) ]

/-- Only the optional `replacedBy` field is defaulted for lifecycle elements. -/
def defaultLifecycleJson : Json :=
  Json.mkObj [("replacedBy", Json.null)]

/-- Optional `digest` is defaulted for component artifact elements. -/
def defaultComponentArtifactJson : Json :=
  Json.mkObj [("digest", Json.null)]

/-- Optional `rule` is defaulted for waiver elements. -/
def defaultWaiverJson : Json :=
  Json.mkObj [("rule", Json.null)]

/-- Optional approval metadata is defaulted for zone gateway elements. -/
def defaultGatewayJson : Json :=
  Json.mkObj [("approver", Json.null), ("expiresAt", Json.null)]

/-- Optional `compensatingConnector` is defaulted for connector protocol elements. -/
def defaultConnectorProtocolJson : Json :=
  Json.mkObj [("compensatingConnector", Json.null)]

/-- Optional runtime observation metadata is defaulted for observation elements. -/
def defaultObservationJson : Json :=
  Json.mkObj
    [ ("environment", Json.null)
    , ("collectedAt", Json.null)
    , ("source", Json.null)
    , ("digest", Json.null) ]

/-- Apply an optional-field JSON template to each element of an array. -/
def applyArrayTemplate (fuel : Nat) (template : Json) : Json → Json
  | Json.arr elements => Json.arr (elements.map (fun e => mergeJsonFuel fuel template e))
  | other => other

def normalizeArchitectureFields (j : Json) : Json :=
  match j with
  | Json.obj map =>
      let entries := map.toList.map (fun entry =>
        match entry.1 with
        | "assessments" => ("assessments", applyArrayTemplate 3 defaultAssessmentJson entry.2)
        | "lifecycle" => ("lifecycle", applyArrayTemplate 3 defaultLifecycleJson entry.2)
        | "waivers" => ("waivers", applyArrayTemplate 3 defaultWaiverJson entry.2)
        | "zoneGateways" => ("zoneGateways", applyArrayTemplate 3 defaultGatewayJson entry.2)
        | "componentArtifacts" => ("componentArtifacts", applyArrayTemplate 3 defaultComponentArtifactJson entry.2)
        | "connectorProtocols" => ("connectorProtocols", applyArrayTemplate 3 defaultConnectorProtocolJson entry.2)
        | _ => entry)
      Json.mkObj entries
  | other => other

def mergeArchitectureDefaults (userJson : Json) : Json :=
  normalizeArchitectureFields (mergeJsonFuel 6 (toJson ({} : Architecture)) userJson)

/-- Normalize only the nested `architecture` of a variant element. Required
variant fields (`optionId`, `architecture`) are not synthesized. -/
def normalizeVariantElement (element : Json) : Json :=
  match element with
  | Json.obj map =>
      Json.mkObj (map.toList.map (fun entry =>
        match entry.1 with
        | "architecture" => ("architecture", mergeArchitectureDefaults entry.2)
        | _ => entry))
  | other => other

/-- Default template for optional TradeStudy fields; `architecture` is required
and intentionally absent here so omissions are rejected explicitly. -/
def defaultTradeStudyJson : Json :=
  Json.mkObj
    [ ("options", Json.arr #[])
    , ("chosen", Json.null)
    , ("goalWeights", Json.arr #[])
    , ("weightedOptions", Json.arr #[])
    , ("variants", Json.arr #[]) ]

def mergeTradeStudyDefaults (userJson : Json) : Json :=
  match mergeJsonFuel 6 defaultTradeStudyJson userJson with
  | Json.obj map =>
      let entries := map.toList.map (fun entry =>
        match entry.1 with
        | "architecture" => ("architecture", mergeArchitectureDefaults entry.2)
        | "variants" =>
            ("variants", match entry.2 with
              | Json.arr elements => Json.arr (elements.map normalizeVariantElement)
              | other => other)
        | _ => entry)
      Json.mkObj entries
  | other => other

/-! ## Strict JSON key validation -/

/-- Field names of a type's derived JSON encoding. -/
def allowedKeysOf {α : Type} [Inhabited α] [ToJson α] : List String :=
  match toJson (default : α) with
  | .obj map => map.toList.map Prod.fst
  | _ => []

def checkObjectKeys {α : Type} [Inhabited α] [ToJson α]
    (ptr : String) (j : Json) (extraAllowed : List String := []) :
    Except String Unit :=
  match j with
  | .obj map =>
      let allowed := allowedKeysOf (α := α) ++ extraAllowed
      let unknown := (map.toList.map Prod.fst).filter (fun k => !allowed.contains k)
      match unknown with
      | [] => .ok ()
      | k :: _ => .error s!"unknown field at {ptr}.{k}"
  | _ => .error s!"{ptr}: expected JSON object"

def checkArrayWith (ptr : String) (item : String → Json → Except String Unit)
    : Json → Except String Unit
  | .arr xs =>
      let rec go (i : Nat) : List Json → Except String Unit
        | [] => .ok ()
        | x :: rest => do
            item s!"{ptr}[{i}]" x
            go (i + 1) rest
      go 0 xs.toList
  | _ => .error s!"{ptr}: expected JSON array"

def checkObjectArray {α : Type} [Inhabited α] [ToJson α]
    (ptr : String) (j : Json) : Except String Unit :=
  checkArrayWith ptr (fun p v => checkObjectKeys (α := α) p v) j

def validateWeightedOptionArray (ptr : String) (j : Json) : Except String Unit :=
  checkArrayWith ptr (fun p v => do
    checkObjectKeys (α := WeightedOption) p v
    match v with
    | .obj map =>
        match map.get? "scores" with
        | some scores => checkObjectArray (α := PartialScore) s!"{p}.scores" scores
        | none => pure ()
    | _ => pure ()) j

def validateArchitectureKeys (ptr : String) (allowSchema : Bool) (j : Json) :
    Except String Unit :=
  let extra := if allowSchema then ["$schema"] else []
  checkObjectKeys (α := Architecture) ptr j extra >>= fun _ =>
  match j with
  | .obj map =>
      let rec go (entries : List (String × Json)) : Except String Unit :=
        match entries with
        | [] => .ok ()
        | (k, v) :: rest =>
            let p := s!"{ptr}.{k}"
            let step : Except String Unit :=
              match k with
              | "componentOwners" => checkObjectArray (α := OwnerOf) p v
              | "ports" => checkObjectArray (α := Port) p v
              | "connectors" => checkObjectArray (α := Connector) p v
              | "stores" => checkObjectArray (α := DataStore) p v
              | "storeOwners" => checkObjectArray (α := OwnerOf) p v
              | "writes" => checkObjectArray (α := WriteAccess) p v
              | "reads" => checkObjectArray (α := ReadAccess) p v
              | "placements" => checkObjectArray (α := Placement) p v
              | "componentArtifacts" => checkObjectArray (α := ComponentArtifact) p v
              | "goals" => checkObjectArray (α := Goal) p v
              | "goalOwners" => checkObjectArray (α := OwnerOf) p v
              | "scenarios" => checkObjectArray (α := Scenario) p v
              | "fitnessFunctions" => checkObjectArray (α := FitnessFunction) p v
              | "assessments" => checkObjectArray (α := Assessment) p v
              | "decisions" => checkObjectArray (α := Decision) p v
              | "decisionOwners" => checkObjectArray (α := OwnerOf) p v
              | "principals" => checkObjectArray (α := Principal) p v
              | "modules" => checkObjectArray (α := Module) p v
              | "moduleDependencies" => checkObjectArray (α := ModuleDependency) p v
              | "layers" => checkObjectArray (α := Layer) p v
              | "moduleLayers" => checkObjectArray (α := ModuleLayer) p v
              | "portContracts" => checkObjectArray (α := PortContract) p v
              | "environments" => checkObjectArray (α := Environment) p v
              | "environmentUnits" => checkObjectArray (α := EnvironmentUnit) p v
              | "failureDomains" => checkObjectArray (α := FailureDomain) p v
              | "unitDomains" => checkObjectArray (α := UnitDomain) p v
              | "replicaPolicies" => checkObjectArray (α := ComponentReplicaPolicy) p v
              | "separationRequirements" => checkObjectArray (α := SeparationRequirement) p v
              | "trustZones" => checkObjectArray (α := TrustZone) p v
              | "componentZones" => checkObjectArray (α := ComponentZone) p v
              | "dataClassifications" => checkObjectArray (α := StoreClassification) p v
              | "componentClearances" => checkObjectArray (α := ComponentClearance) p v
              | "zoneGateways" => checkObjectArray (α := ZoneGateway) p v
              | "scenarioThresholds" => checkObjectArray (α := ScenarioThreshold) p v
              | "evidenceSources" => checkObjectArray (α := EvidenceSource) p v
              | "decisionRecords" => checkObjectArray (α := DecisionRecord) p v
              | "decisionLinks" => checkObjectArray (α := DecisionLink) p v
              | "lifecycle" => checkObjectArray (α := LifecycleRecord) p v
              | "migrations" => checkObjectArray (α := Migration) p v
              | "waivers" => checkObjectArray (α := Waiver) p v
              | "declassifiers" => checkObjectArray (α := Declassifier) p v
              | "connectorProtocols" => checkObjectArray (α := ConnectorProtocol) p v
              | "attesters" => checkObjectArray (α := Attester) p v
              | _ => .ok ()
            step >>= fun _ => go rest
      go map.toList
  | _ => .error s!"{ptr}: expected JSON object for Architecture"

def validateVariantArray (ptr : String) (j : Json) : Except String Unit :=
  checkArrayWith ptr (fun p v => do
    checkObjectKeys (α := OptionVariant) p v
    match v with
    | .obj map =>
        match map.get? "architecture" with
        | some arch => validateArchitectureKeys s!"{p}.architecture" true arch
        | none => pure ()
    | _ => pure ()) j

def validateTradeStudyKeys (ptr : String) (allowSchema : Bool) (j : Json) :
    Except String Unit :=
  let extra := if allowSchema then ["$schema"] else []
  checkObjectKeys (α := TradeStudy) ptr j extra >>= fun _ =>
  match j with
  | .obj map =>
      let rec go (entries : List (String × Json)) : Except String Unit :=
        match entries with
        | [] => .ok ()
        | (k, v) :: rest =>
            let p := s!"{ptr}.{k}"
            let step : Except String Unit :=
              match k with
              | "architecture" => validateArchitectureKeys p true v
              | "options" => checkObjectArray (α := DesignOption) p v
              | "goalWeights" => checkObjectArray (α := GoalWeight) p v
              | "weightedOptions" => validateWeightedOptionArray p v
              | "variants" => validateVariantArray p v
              | _ => .ok ()
            step >>= fun _ => go rest
      go map.toList
  | _ => .error s!"{ptr}: expected JSON object for TradeStudy"

def validatePolicyProfileKeys (ptr : String) (j : Json) : Except String Unit :=
  checkObjectKeys (α := PolicyProfile) ptr j

def validateObservationsKeys (ptr : String) (j : Json) : Except String Unit :=
  match j with
  | .arr xs =>
      checkArrayWith ptr (fun p v => checkObjectKeys (α := RuntimeObservation) p v) (Json.arr xs)
  | _ => .error s!"{ptr}: runtime observations must be a JSON array"

/-! ## Parsers -/

/-- Parse a JSON string into an `Architecture` value with strict unknown-key
checking when `allowUnknown` is false. Omitted optional object fields are
filled; required array-element fields are still required. -/
def parseArchitectureJsonWith (allowUnknown : Bool) (input : String) :
    Except String Architecture := do
  let json ← Json.parse input
  if !allowUnknown then
    validateArchitectureKeys "$" true json
  FromJson.fromJson? (mergeArchitectureDefaults json)

def parseArchitectureJson (input : String) : Except String Architecture :=
  parseArchitectureJsonWith false input

/-- Parse a trade study with strict unknown-key checking unless opted out. -/
def parseTradeStudyJsonWith (allowUnknown : Bool) (input : String) :
    Except String TradeStudy := do
  let json ← Json.parse input
  if !allowUnknown then
    validateTradeStudyKeys "$" true json
  match json with
  | Json.obj map =>
      match map.get? "architecture" with
      | none => throw "missing required field at $.architecture"
      | some _ => FromJson.fromJson? (mergeTradeStudyDefaults json)
  | _ => throw "TradeStudy input must be a JSON object"

def parseTradeStudyJson (input : String) : Except String TradeStudy :=
  parseTradeStudyJsonWith false input

/-- Parse a JSON object of policy fields overlaid on `PolicyProfile.standard`. -/
def parsePolicyJsonWith (allowUnknown : Bool) (input : String) :
    Except String PolicyProfile := do
  let json ← Json.parse input
  if !allowUnknown then
    validatePolicyProfileKeys "$" json
  match json with
  | .obj _ => FromJson.fromJson? (mergeJsonFuel 2 (toJson PolicyProfile.standard) json)
  | _ => throw "policy profile must be a JSON object"

def parsePolicyJson (input : String) : Except String PolicyProfile :=
  parsePolicyJsonWith false input

/-- Parse a JSON array of runtime observations. Optional fields are defaulted;
unknown keys are rejected unless `allowUnknown`. -/
def parseRuntimeObservationsJsonWith (allowUnknown : Bool) (input : String) :
    Except String (List RuntimeObservation) := do
  let json ← Json.parse input
  if !allowUnknown then
    validateObservationsKeys "$" json
  match json with
  | Json.arr elements =>
      let normalized := Json.arr (elements.map (mergeJsonFuel 3 defaultObservationJson))
      FromJson.fromJson? normalized
  | _ => throw "runtime observations must be a JSON array"

def parseRuntimeObservationsJson (input : String) :
    Except String (List RuntimeObservation) :=
  parseRuntimeObservationsJsonWith false input

/-! ## Baseline files -/

/-- A set of fingerprinted legacy violations accepted by CLI ratchet runs. -/
structure BaselineFile where
  schemaVersion : String := "1.0.0"
  entries : List String := []
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

def parseBaselineJsonWith (allowUnknown : Bool) (input : String) :
    Except String BaselineFile := do
  let json ← Json.parse input
  if !allowUnknown then
    checkObjectKeys (α := BaselineFile) "$" json
  match json with
  | .obj map =>
      if !(map.toList.any (fun e => e.1 == "schemaVersion")) then
        throw "missing required field at $.schemaVersion"
      else
        FromJson.fromJson? (mergeJsonFuel 3 (toJson ({} : BaselineFile)) json)
  | _ => throw "baseline must be a JSON object"

def parseBaselineJson (input : String) : Except String BaselineFile :=
  parseBaselineJsonWith false input

def encodeBaselineFile (value : BaselineFile) : String :=
  (toJson value).compress

/-! ## Encoders -/

/-- Compact JSON encoding with deterministic object key order (derived). -/
def encodeJson {α : Type} [ToJson α] (value : α) : String :=
  (toJson value).compress

def encodeArchitecture (value : Architecture) : String :=
  encodeJson value

def encodeTradeStudy (value : TradeStudy) : String :=
  encodeJson value

def encodePolicyProfile (value : PolicyProfile) : String :=
  encodeJson value

def encodeArchitectureReport (value : ArchitectureGateReport) : String :=
  encodeJson value

def encodeTradeStudyReport (value : TradeStudyGateReport) : String :=
  encodeJson value

end Architecture.IO
