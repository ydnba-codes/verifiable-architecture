import Std
import Lean.Data.Json
import Architecture.Kernel.Syntax
import Architecture.Semantics.Evidence
import Architecture.Kernel.Witness

namespace Architecture

open Lean

/-- The first declared threshold for scenario `sid`, if any. -/
def thresholdFor (A : Architecture) (sid : Id) : Option ScenarioThreshold :=
  A.scenarioThresholds.find? (fun t => t.scenario == sid)

/-- Evaluate a threshold's integer comparison. -/
def thresholdMet (t : ScenarioThreshold) (value : Nat) : Bool :=
  match t.op with
  | .atLeast => t.target <= value
  | .atMost => value <= t.target
  | .equal => value == t.target

/-- A structured quantitative problem for one threshold. -/
inductive ThresholdIssue where
  | missingObservation (scenario : Id)
  | missingMeasuredValue (scenario : Id)
  | missingMeasuredUnit (scenario : Id) (unit : Id)
  | unitMismatch (scenario : Id) (expected : Id) (actual : Id)
  | thresholdViolation (scenario : Id) (observed : Nat)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Check all scenario thresholds in declaration order against provenance-valid
passing evidence. Observed units must match the declared threshold unit. -/
def quantitativeIssues (A : Architecture) : List ThresholdIssue :=
  A.scenarioThresholds.flatMap (fun t =>
    let passes :=
      (scenarioAssessments A t.scenario).filter (fun a => a.verdict == .pass)
    if passes.isEmpty then
      [.missingObservation t.scenario]
    else
      passes.flatMap (fun a =>
        match a.observed, a.observedUnit with
        | none, _ => [.missingMeasuredValue t.scenario]
        | some _, none => [.missingMeasuredUnit t.scenario t.unit]
        | some _, some u =>
            if u != t.unit then [.unitMismatch t.scenario t.unit u]
            else
              match a.observed with
              | none => [.missingMeasuredValue t.scenario]
              | some v =>
                  if thresholdMet t v then []
                  else [.thresholdViolation t.scenario v]))

/-- Every declared scenario threshold is backed by a passing measurement that
meets its target. -/
def quantitativeOk (A : Architecture) : Bool :=
  quantitativeIssues A = []

namespace Examples.Quantitative

open Architecture

def withThreshold (target : Nat) : Architecture :=
  { baseArchitecture with
    scenarioThresholds :=
      [⟨"checkout-latency", "ms", .atMost, target⟩] }

/-- The base assessment measures 120 ms, which meets a 150 ms budget. -/
theorem atMost_met_clean :
    quantitativeIssues (withThreshold 150) = [] := by
  decide

theorem atMost_met_ok : quantitativeOk (withThreshold 150) = true := by
  decide

/-- The same 120 ms measurement violates a 100 ms budget. -/
theorem atMost_violated :
    quantitativeIssues (withThreshold 100) =
      [.thresholdViolation "checkout-latency" 120] := by
  decide

/-- A passing assessment without an observed value is not proof of compliance. -/
def noObservedValue : Architecture :=
  { withThreshold 150 with
    assessments :=
      [ { scenario := "checkout-latency"
        , verdict := .pass
        , source := "ci-checkout"
        , artifactVersion := 1
        , recordedAt := 50
        , expiresAt := some 200
        , observed := none
        , observedUnit := some "ms" } ] }

theorem missing_measured_value :
    quantitativeIssues noObservedValue =
      [.missingMeasuredValue "checkout-latency"] := by
  decide

/-- With no passing assessment at all, the threshold is unobserved. -/
def noAssessments : Architecture :=
  { withThreshold 150 with assessments := [] }

theorem missing_observation :
    quantitativeIssues noAssessments =
      [.missingObservation "checkout-latency"] := by
  decide

/-- No threshold declarations means no quantitative issues. -/
theorem no_threshold_clean :
    quantitativeIssues baseArchitecture = [] := by
  decide

theorem no_threshold_ok :
    quantitativeOk baseArchitecture = true := by
  decide

/-- A failing assessment is not evidence of compliance. -/
def failingAssessment : Architecture :=
  { withThreshold 150 with
    assessments :=
      [ { scenario := "checkout-latency"
        , verdict := .fail
        , source := "ci-checkout"
        , artifactVersion := 1
        , recordedAt := 50
        , expiresAt := some 200
        , observed := some 120
        , observedUnit := some "ms" } ] }

theorem failing_is_unobserved :
    quantitativeIssues failingAssessment =
      [.missingObservation "checkout-latency"] := by
  decide

/-- `atLeast`, `atMost`, and `equal` comparisons. -/
theorem comparisons :
    thresholdMet ⟨"s", "ms", .atLeast, 100⟩ 100 = true ∧
    thresholdMet ⟨"s", "ms", .atLeast, 100⟩ 99 = false ∧
    thresholdMet ⟨"s", "ms", .atMost, 100⟩ 100 = true ∧
    thresholdMet ⟨"s", "ms", .atMost, 100⟩ 101 = false ∧
    thresholdMet ⟨"s", "ms", .equal, 100⟩ 100 = true ∧
    thresholdMet ⟨"s", "ms", .equal, 100⟩ 101 = false := by
  decide

theorem thresholdFor_found :
    thresholdFor (withThreshold 150) "checkout-latency" =
      some ⟨"checkout-latency", "ms", .atMost, 150⟩ := by
  decide

theorem thresholdFor_missing :
    thresholdFor baseArchitecture "checkout-latency" = none := by
  decide

end Examples.Quantitative

end Architecture
