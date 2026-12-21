import Architecture.Semantics.Weighted
import Architecture.Specs.Common

namespace Architecture

def GoalWeightLookup (S : TradeStudy) (gid : Id) : Option Nat → Prop
  | some n =>
      ∃ w : GoalWeight,
        FirstWhere (fun x : GoalWeight => x.goal = gid) S.goalWeights w ∧
          w.weight = n
  | none =>
      FirstMatch (fun x : GoalWeight => x.goal = gid) S.goalWeights none

def GoalWeightValueSpec (S : TradeStudy) (gid : Id) (n : Nat) : Prop :=
  GoalWeightLookup S gid (some n) ∨
    (GoalWeightLookup S gid none ∧ n = 0)

def WeightedOptionLookup (S : TradeStudy) (optionId : Id) :
    Option WeightedOption → Prop
  | some wo =>
      FirstWhere (fun x : WeightedOption => x.optionId = optionId)
        S.weightedOptions wo
  | none =>
      FirstMatch (fun x : WeightedOption => x.optionId = optionId)
        S.weightedOptions none

def PartialScoreLookup (S : TradeStudy) (optionId goal : Id) :
    Option PartialScore → Prop
  | some sc =>
      ∃ wo : WeightedOption,
        FirstWhere (fun x : WeightedOption => x.optionId = optionId)
          S.weightedOptions wo ∧
        FirstWhere (fun x : PartialScore => x.goal = goal) wo.scores sc
  | none =>
      FirstMatch (fun x : WeightedOption => x.optionId = optionId)
          S.weightedOptions none ∨
        ∃ wo : WeightedOption,
          FirstWhere (fun x : WeightedOption => x.optionId = optionId)
            S.weightedOptions wo ∧
          FirstMatch (fun x : PartialScore => x.goal = goal) wo.scores none

def LowerTermSpec (S : TradeStudy) (optionId gid : Id) (term : Nat) : Prop :=
  ∃ wsc : Option Nat, ∃ psc : Option PartialScore,
    GoalWeightLookup S gid wsc ∧
      PartialScoreLookup S optionId gid psc ∧
      term = match wsc, psc with
        | some w, some sc => sc.low * w
        | _, _ => 0

def UpperTermSpec (S : TradeStudy) (optionId gid : Id) (term : Nat) : Prop :=
  ∃ wsc : Option Nat, ∃ psc : Option PartialScore,
    GoalWeightLookup S gid wsc ∧
      PartialScoreLookup S optionId gid psc ∧
      term = match wsc, psc with
        | some w, some sc => sc.high * w
        | _, _ => 0

inductive UtilityLowerSpec (S : TradeStudy) (optionId : Id) :
    List Goal → Nat → Prop
  | nil : UtilityLowerSpec S optionId [] 0
  | cons {g gs term rest} :
      LowerTermSpec S optionId g.id term →
      UtilityLowerSpec S optionId gs rest →
      UtilityLowerSpec S optionId (g :: gs) (term + rest)

inductive UtilityUpperSpec (S : TradeStudy) (optionId : Id) :
    List Goal → Nat → Prop
  | nil : UtilityUpperSpec S optionId [] 0
  | cons {g gs term rest} :
      UpperTermSpec S optionId g.id term →
      UtilityUpperSpec S optionId gs rest →
      UtilityUpperSpec S optionId (g :: gs) (term + rest)

def UtilityLowerValueSpec (S : TradeStudy) (optionId : Id) (n : Nat) : Prop :=
  UtilityLowerSpec S optionId S.architecture.goals n

def UtilityUpperValueSpec (S : TradeStudy) (optionId : Id) (n : Nat) : Prop :=
  UtilityUpperSpec S optionId S.architecture.goals n

def RobustlyDominatesSpec (S : TradeStudy) (better worse : Id) : Prop :=
  better ≠ worse ∧
    ∃ bl bu wl wu,
      UtilityLowerValueSpec S better bl ∧ UtilityUpperValueSpec S better bu ∧
      UtilityLowerValueSpec S worse wl ∧ UtilityUpperValueSpec S worse wu ∧
      bl ≥ wu ∧ bu > wu

end Architecture

namespace Architecture

theorem goalWeightFor_eq_iff (S : TradeStudy) (gid : Id) (n : Nat) :
    goalWeightFor S gid = n ↔ GoalWeightValueSpec S gid n := by
  unfold goalWeightFor GoalWeightValueSpec
  cases h : S.goalWeights.find? (fun w => w.goal == gid) with
  | none =>
      have hnone := (find?_eq_none_iff_firstMatch
        (p := fun w : GoalWeight => w.goal == gid) (l := S.goalWeights)).1 h
      have hnone' : FirstMatch (fun x : GoalWeight => x.goal = gid) S.goalWeights none := by
        simpa [beq_iff_eq] using hnone
      simp only [h]
      constructor
      · intro hn
        exact Or.inr ⟨hnone', hn.symm⟩
      · rintro (⟨w, hfw, hwt⟩ | ⟨_, hn⟩)
        · have hfw' : FirstWhere (fun x : GoalWeight => x.goal = gid) S.goalWeights w := by
            simpa [beq_iff_eq] using hfw
          exact absurd hfw'.1 (hnone' w (firstWhere_mem hfw'))
        · exact hn.symm
  | some w =>
      have hsome := (find?_eq_some_iff_firstWhere
        (p := fun w : GoalWeight => w.goal == gid) (l := S.goalWeights) (a := w)).1 h
      have hsome' : FirstWhere (fun x : GoalWeight => x.goal = gid) S.goalWeights w := by
        simpa [beq_iff_eq] using hsome
      simp only [h]
      constructor
      · intro hn
        exact Or.inl ⟨w, hsome', hn⟩
      · rintro (⟨w', hfw', hwt⟩ | ⟨hnone', hn⟩)
        · have heq := firstWhere_unique hfw' hsome'
          subst heq
          exact hwt
        · exact absurd hsome'.1 (hnone' w (firstWhere_mem hsome'))

theorem weightedOptionFor_eq_iff (S : TradeStudy) (oid : Id) (o : Option WeightedOption) :
    weightedOptionFor S oid = o ↔ WeightedOptionLookup S oid o := by
  unfold weightedOptionFor WeightedOptionLookup
  cases o with
  | none =>
      rw [find?_eq_none_iff_firstMatch]
      simp [FirstMatch, beq_iff_eq]
  | some wo =>
      rw [find?_eq_some_iff_firstWhere]
      simp [beq_iff_eq]

end Architecture
