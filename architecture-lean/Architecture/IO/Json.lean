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
  Json.mkObj [("expiresAt", Json.null), ("observed", Json.null)]

/-- Only the optional `replacedBy` field is defaulted for lifecycle elements. -/
def defaultLifecycleJson : Json :=
  Json.mkObj [("replacedBy", Json.null)]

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

/-- Parse a JSON string into an `Architecture` value, filling omitted/default
object fields. Required array-element fields are still required. -/
def parseArchitectureJson (input : String) : Except String Architecture := do
  let json ← Json.parse input
  FromJson.fromJson? (mergeArchitectureDefaults json)

/-- Parse a JSON string into a `TradeStudy` value, filling omitted optional
object fields. `architecture` and required variant fields must be present. -/
def parseTradeStudyJson (input : String) : Except String TradeStudy := do
  let json ← Json.parse input
  match json with
  | Json.obj map =>
      match map.get? "architecture" with
      | none => throw "missing required field 'architecture'"
      | some _ => FromJson.fromJson? (mergeTradeStudyDefaults json)
  | _ => throw "TradeStudy input must be a JSON object"

/-- Parse a JSON array of runtime observations. -/
def parseRuntimeObservationsJson (input : String) :
    Except String (List RuntimeObservation) := do
  let json ← Json.parse input
  FromJson.fromJson? json

/-- Reconciliation report against external runtime observations. -/
structure RuntimeReconciliationReport where
  architectureValid : Bool
  issues : List RuntimeIssue
  clean : Bool
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

def runtimeReconciliationReport (A : Architecture)
    (observations : List RuntimeObservation) : RuntimeReconciliationReport :=
  let issues := runtimeIssues A observations
  { architectureValid := architectureValid A
    issues := issues
    clean := architectureValid A && issues.isEmpty }

/-- Compact JSON encoding with deterministic object key order (derived). -/
def encodeJson {α : Type} [ToJson α] (value : α) : String :=
  (toJson value).compress

def encodeArchitecture (value : Architecture) : String :=
  encodeJson value

def encodeTradeStudy (value : TradeStudy) : String :=
  encodeJson value

def encodeArchitectureReport (value : ArchitectureGateReport) : String :=
  encodeJson value

def encodeTradeStudyReport (value : TradeStudyGateReport) : String :=
  encodeJson value

end Architecture.IO
