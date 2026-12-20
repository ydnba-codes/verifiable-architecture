import Lean
import Architecture
import Architecture.IO.Json

open Architecture
open Architecture.IO
open Lean

def parseProfile : String → Option PolicyProfile
  | "minimal" => some PolicyProfile.minimal
  | "standard" => some PolicyProfile.standard
  | "strict" => some PolicyProfile.strict
  | _ => none

def usage : String :=
  "usage: architecture-check validate-architecture FILE [--minimal|--standard|--strict|--profile NAME]\n" ++
  "       architecture-check validate-trade FILE [--minimal|--standard|--strict|--profile NAME]\n" ++
  "       architecture-check reconcile-architecture FILE OBSERVATIONS_FILE"

def emitError (message : String) : IO UInt32 := do
  IO.println (encodeJson (Json.mkObj
    [("accepted", Json.bool false), ("error", Json.str message)]))
  pure 2

def emitUsageError (message : String) : IO UInt32 := do
  IO.eprintln usage
  emitError message

def readFileSafe (path : String) : IO (Except String String) := do
  try
    let content ← IO.FS.readFile path
    pure (.ok content)
  catch e =>
    pure (.error s!"cannot read '{path}': {e}")

def loadArchitecture (path : String) : IO (Except String Architecture) := do
  match ← readFileSafe path with
  | .error message => pure (.error message)
  | .ok input => pure (parseArchitectureJson input)

def loadTradeStudy (path : String) : IO (Except String TradeStudy) := do
  match ← readFileSafe path with
  | .error message => pure (.error message)
  | .ok input => pure (parseTradeStudyJson input)

def loadObservations (path : String) : IO (Except String (List RuntimeObservation)) := do
  match ← readFileSafe path with
  | .error message => pure (.error message)
  | .ok input => pure (parseRuntimeObservationsJson input)

def parseFileAndProfile : List String → Except String (String × PolicyProfile)
  | [file] => .ok (file, PolicyProfile.standard)
  | [file, "--minimal"] => .ok (file, PolicyProfile.minimal)
  | [file, "--standard"] => .ok (file, PolicyProfile.standard)
  | [file, "--strict"] => .ok (file, PolicyProfile.strict)
  | [file, "--profile", name] =>
      match parseProfile name with
      | some profile => .ok (file, profile)
      | none => .error ("invalid profile: " ++ name)
  | _ => .error "invalid command line arguments"

def runValidateArchitecture (args : List String) : IO UInt32 := do
  match parseFileAndProfile args with
  | .error message => emitUsageError message
  | .ok (file, profile) =>
      match ← loadArchitecture file with
      | .error message => emitError message
      | .ok architecture =>
          let report := gateReport profile architecture
          IO.println (encodeArchitectureReport report)
          pure (if report.accepted then 0 else 1)

def runValidateTrade (args : List String) : IO UInt32 := do
  match parseFileAndProfile args with
  | .error message => emitUsageError message
  | .ok (file, profile) =>
      match ← loadTradeStudy file with
      | .error message => emitError message
      | .ok study =>
          let report := tradeStudyGateReport profile study
          IO.println (encodeTradeStudyReport report)
          pure (if report.accepted then 0 else 1)

def runReconcile (args : List String) : IO UInt32 := do
  match args with
  | [file, observationsFile] =>
      match ← loadArchitecture file with
      | .error message => emitError ("architecture: " ++ message)
      | .ok architecture =>
          match ← loadObservations observationsFile with
          | .error message => emitError ("observations: " ++ message)
          | .ok observations =>
              let report := runtimeReconciliationReport architecture observations
              IO.println (encodeJson report)
              pure (if report.clean then 0 else 1)
  | _ => emitUsageError "reconcile-architecture expects FILE OBSERVATIONS_FILE"

def main (args : List String) : IO UInt32 := do
  match args with
  | "validate-architecture" :: rest => runValidateArchitecture rest
  | "validate-trade" :: rest => runValidateTrade rest
  | "reconcile-architecture" :: rest => runReconcile rest
  | _ => emitUsageError "invalid command line"

