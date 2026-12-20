import Std
import Lean.Data.Json
import Architecture.Kernel.Syntax
import Architecture.Semantics.Tradeoffs
import Architecture.Kernel.Witness

namespace Architecture

open Lean

/-- Weight assigned to goal `gid`; missing weights default to zero. -/
def goalWeightFor (S : TradeStudy) (gid : Id) : Nat :=
  match S.goalWeights.find? (fun w => w.goal == gid) with
  | some w => w.weight
  | none => 0

/-- Weighted-score entry for an option, if present. -/
def weightedOptionFor (S : TradeStudy) (optionId : Id) : Option WeightedOption :=
  S.weightedOptions.find? (fun wo => wo.optionId == optionId)

/-- Partial score for option `optionId` on goal `goal`, if present. -/
def partialScoreFor (S : TradeStudy) (optionId goal : Id) : Option PartialScore :=
  match weightedOptionFor S optionId with
  | none => none
  | some wo => wo.scores.find? (fun sc => sc.goal == goal)

/-- Lower utility bound: sum of `low * weight` over declared goals.
Missing scores or weights contribute zero. -/
def utilityLower (S : TradeStudy) (optionId : Id) : Nat :=
  (S.architecture.goals.map (fun g =>
    match partialScoreFor S optionId g.id with
    | none => 0
    | some score => score.low * goalWeightFor S g.id)).sum

/-- Upper utility bound: sum of `high * weight` over declared goals.
Missing scores or weights contribute zero. -/
def utilityUpper (S : TradeStudy) (optionId : Id) : Nat :=
  (S.architecture.goals.map (fun g =>
    match partialScoreFor S optionId g.id with
    | none => 0
    | some score => score.high * goalWeightFor S g.id)).sum

/-- Conservative interval dominance: `better` has distinct ID, its lower
utility reaches `worse`'s upper utility, and its upper utility strictly
exceeds `worse`'s upper utility. -/
def robustlyDominates (S : TradeStudy) (better worse : Id) : Bool :=
  (better != worse) &&
  (utilityLower S better >= utilityUpper S worse) &&
  (utilityUpper S better > utilityUpper S worse)

/-- Options in `S.options` that robustly dominate the resolved chosen option.
Empty when no chosen option resolves. -/
def weightedChosenDominatedBy (S : TradeStudy) : List Id :=
  match chosenOption S with
  | none => []
  | some chosen =>
      (S.options.filter (fun o =>
        robustlyDominates S o.id chosen.id)).map DesignOption.id

/-- Options not robustly dominated by any explored option, in declaration
order. Strict/irreflexive dominance prevents an option from excluding itself. -/
def weightedFrontier (S : TradeStudy) : List Id :=
  (S.options.filter (fun o =>
    !(S.options.any (fun other =>
      robustlyDominates S other.id o.id)))).map DesignOption.id

namespace Examples.Weighted

open Architecture

/-- `a` scores `[0, 0]`, `b` scores `[5, 10]`, `c` scores `[7, 8]` on the
single base goal with weight 2, giving utilities `[0, 0]`, `[10, 20]`, and
`[14, 16]` respectively. -/
def weightedStudy : TradeStudy where
  architecture := baseArchitecture
  options :=
    [ ⟨"a", []⟩
    , ⟨"b", ["checkout-correctness"]⟩
    , ⟨"c", ["checkout-correctness"]⟩ ]
  chosen := some "a"
  goalWeights := [⟨"checkout-correctness", 2⟩]
  weightedOptions :=
    [ ⟨"a", [⟨"checkout-correctness", 0, 0⟩]⟩
    , ⟨"b", [⟨"checkout-correctness", 5, 10⟩]⟩
    , ⟨"c", [⟨"checkout-correctness", 7, 8⟩]⟩ ]

theorem goalWeight_present :
    goalWeightFor weightedStudy "checkout-correctness" = 2 := by
  decide

theorem goalWeight_missing :
    goalWeightFor weightedStudy "missing-goal" = 0 := by
  decide

theorem partialScore_b :
    partialScoreFor weightedStudy "b" "checkout-correctness" =
      some ⟨"checkout-correctness", 5, 10⟩ := by
  decide

theorem partialScore_missing_goal :
    partialScoreFor weightedStudy "b" "missing-goal" = none := by
  decide

theorem partialScore_missing_option :
    partialScoreFor weightedStudy "missing-option" "checkout-correctness" = none := by
  decide

theorem utility_a :
    utilityLower weightedStudy "a" = 0 ∧
    utilityUpper weightedStudy "a" = 0 := by
  decide

theorem utility_b :
    utilityLower weightedStudy "b" = 10 ∧
    utilityUpper weightedStudy "b" = 20 := by
  decide

theorem utility_c :
    utilityLower weightedStudy "c" = 14 ∧
    utilityUpper weightedStudy "c" = 16 := by
  decide

theorem b_robustly_dominates_a :
    robustlyDominates weightedStudy "b" "a" = true := by
  decide

theorem c_robustly_dominates_a :
    robustlyDominates weightedStudy "c" "a" = true := by
  decide

/-- `b`'s lower bound 10 is below `c`'s upper bound 16. -/
theorem b_does_not_robustly_dominate_c :
    robustlyDominates weightedStudy "b" "c" = false := by
  decide

/-- `c`'s lower bound 14 is below `b`'s upper bound 20. -/
theorem c_does_not_robustly_dominate_b :
    robustlyDominates weightedStudy "c" "b" = false := by
  decide

theorem chosen_a_dominated_by_b_and_c :
    weightedChosenDominatedBy weightedStudy = ["b", "c"] := by
  decide

theorem weighted_frontier_b_and_c :
    weightedFrontier weightedStudy = ["b", "c"] := by
  decide

/-- Identical intervals do not strictly dominate one another. -/
def identicalStudy : TradeStudy where
  architecture := baseArchitecture
  options := [⟨"p", []⟩, ⟨"q", []⟩]
  chosen := some "p"
  goalWeights := [⟨"checkout-correctness", 2⟩]
  weightedOptions :=
    [ ⟨"p", [⟨"checkout-correctness", 5, 10⟩]⟩
    , ⟨"q", [⟨"checkout-correctness", 5, 10⟩]⟩ ]

theorem identical_intervals_not_dominating :
    robustlyDominates identicalStudy "p" "q" = false ∧
    robustlyDominates identicalStudy "q" "p" = false := by
  decide

theorem identical_intervals_frontier :
    weightedFrontier identicalStudy = ["p", "q"] := by
  decide

/-- Equal upper utilities are not enough for strict dominance. -/
def upperTieStudy : TradeStudy where
  architecture := baseArchitecture
  options := [⟨"wide", []⟩, ⟨"point", []⟩]
  chosen := some "point"
  goalWeights := [⟨"checkout-correctness", 1⟩]
  weightedOptions :=
    [ ⟨"wide", [⟨"checkout-correctness", 0, 10⟩]⟩
    , ⟨"point", [⟨"checkout-correctness", 10, 10⟩]⟩ ]

theorem upper_tie_not_dominating :
    robustlyDominates upperTieStudy "point" "wide" = false := by
  decide

theorem upper_tie_frontier :
    weightedFrontier upperTieStudy = ["wide", "point"] := by
  decide

/-- A score with no matching goal weight contributes zero. -/
def missingWeightStudy : TradeStudy where
  architecture := baseArchitecture
  options := [⟨"x", []⟩]
  chosen := some "x"
  goalWeights := []
  weightedOptions :=
    [⟨"x", [⟨"checkout-correctness", 100, 200⟩]⟩]

theorem missing_weight_contributes_zero :
    utilityLower missingWeightStudy "x" = 0 ∧
    utilityUpper missingWeightStudy "x" = 0 := by
  decide

/-- A declared weight with no score for the goal contributes zero. -/
def missingScoreStudy : TradeStudy where
  architecture := baseArchitecture
  options := [⟨"x", []⟩]
  chosen := some "x"
  goalWeights := [⟨"checkout-correctness", 10⟩]
  weightedOptions := []

theorem missing_score_contributes_zero :
    utilityLower missingScoreStudy "x" = 0 ∧
    utilityUpper missingScoreStudy "x" = 0 := by
  decide

/-- No resolved chosen option yields no dominated options. -/
def unresolvedChosenStudy : TradeStudy :=
  { weightedStudy with chosen := some "missing-option" }

theorem unresolved_chosen_empty :
    weightedChosenDominatedBy unresolvedChosenStudy = [] := by
  decide

theorem no_chosen_empty :
    weightedChosenDominatedBy { weightedStudy with chosen := none } = [] := by
  decide

end Examples.Weighted

end Architecture
