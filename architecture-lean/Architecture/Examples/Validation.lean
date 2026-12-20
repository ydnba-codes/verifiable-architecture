import Std
import Architecture.Kernel.Witness
import Architecture.Semantics.Validation
import Architecture.Examples.Tradeoffs

namespace Architecture.Examples.Validation

open Architecture

theorem base_architecture_valid : architectureValid baseArchitecture = true := by
  decide

theorem checkArchitecture_base_ok :
    (∃ c : CheckedArchitecture, checkArchitecture baseArchitecture = .ok c) :=
  (checkArchitecture_ok_iff baseArchitecture).2 base_architecture_valid

/-- An orphan contract port is reported as a validation problem. -/
def danglingContractArchitecture : Architecture :=
  { baseArchitecture with
    portContracts := [⟨"missing-port", "orders-api", 1, 0⟩] }

theorem danglingContract_reported :
    ValidationProblem.danglingReference .portContract "missing-port" ∈
      architectureValidationProblems danglingContractArchitecture := by
  decide

theorem danglingContract_not_valid :
    architectureValid danglingContractArchitecture = false := by
  decide

theorem valid_overconstrained_trade_study :
    tradeStudyWellFormed overconstrainedStudy = true := by
  decide

/-- Duplicate option IDs are rejected by validation. The raw executable
analysis no longer hides a same-ID dominator: it reports `"dup"` itself. -/
def duplicateOptionStudy : TradeStudy where
  architecture := tradeArchitecture
  options :=
    [ ⟨"dup", ["latency"]⟩
    , ⟨"dup", ["latency", "cost"]⟩ ]
  chosen := some "dup"

theorem duplicateOption_reported :
    TradeStudyProblem.duplicateOption "dup" ∈
      tradeStudyProblems duplicateOptionStudy := by
  decide

theorem duplicateOption_dominator_not_hidden :
    (analyzeTradeStudy duplicateOptionStudy).chosenDominatedBy = ["dup"] := by
  decide

theorem duplicateOption_not_well_formed :
    tradeStudyWellFormed duplicateOptionStudy = false := by
  decide

def unknownGoalStudy : TradeStudy where
  architecture := tradeArchitecture
  options := [⟨"only", ["latency", "ghost-goal"]⟩]
  chosen := some "only"

theorem unknownGoal_reported :
    TradeStudyProblem.unknownSatisfiedGoal "only" "ghost-goal" ∈
      tradeStudyProblems unknownGoalStudy := by
  decide

def missingChosenStudy : TradeStudy where
  architecture := tradeArchitecture
  options := [⟨"only", ["latency"]⟩]
  chosen := some "missing"

theorem missingChosen_reported :
    TradeStudyProblem.chosenNotFound "missing" ∈
      tradeStudyProblems missingChosenStudy := by
  decide

end Architecture.Examples.Validation

namespace Architecture.Examples.Validation

open Architecture

/-- Expired evidence is rejected by provenance validation and ignored by the
evidence semantics, so the goal becomes unverified rather than satisfied. -/
def staleAssessmentArchitecture : Architecture :=
  { baseArchitecture with asOf := 300 }

theorem staleAssessment_validation_problem :
    ValidationProblem.invalidConstraint .invalidProvenance "checkout-latency" ∈
      architectureValidationProblems staleAssessmentArchitecture := by
  decide

theorem staleAssessment_ignored :
    Issue.goalUnverified "checkout-correctness" ∈
      diagnosticIssues staleAssessmentArchitecture := by
  decide

theorem staleAssessment_not_ok :
    archOk staleAssessmentArchitecture = false := by
  decide

end Architecture.Examples.Validation
