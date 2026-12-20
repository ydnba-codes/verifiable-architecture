import Std
import Lean.Data.Json
import Architecture.Kernel.Axioms
import Architecture.Semantics.Evidence

namespace Architecture

open Lean

structure DesignOption where
  id : Id
  satisfies : List Id
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A goal weight for partial/weighted trade studies. -/
structure GoalWeight where
  goal : Id
  weight : Nat
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Partial, interval-valued goal satisfaction for one option. -/
structure PartialScore where
  goal : Id
  low : Nat
  high : Nat
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Weighted/partial/uncertain scores attached to an option ID. -/
structure WeightedOption where
  optionId : Id
  scores : List PartialScore
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- An option bound to a concrete architecture variant. -/
structure OptionVariant where
  optionId : Id
  architecture : Architecture
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- A finite trade study. Raw inputs are accepted for analysis; use
`checkTradeStudy`/`tradeStudyWellFormed` when validity is required. Every
notion below is relative to the explored option set. -/
structure TradeStudy where
  architecture : Architecture
  options : List DesignOption := []
  chosen : Option Id := none
  goalWeights : List GoalWeight := []
  weightedOptions : List WeightedOption := []
  variants : List OptionVariant := []
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

def optionById (S : TradeStudy) (oid : Id) : Option DesignOption :=
  S.options.find? (fun o => o.id == oid)

def chosenOption (S : TradeStudy) : Option DesignOption :=
  match S.chosen with
  | none => none
  | some oid => optionById S oid

/-- Executable membership of a goal in an option's satisfied set. -/
def optionSatisfies (o : DesignOption) (gid : Id) : Bool :=
  o.satisfies.contains gid

def criticalGoals (A : Architecture) : List Goal :=
  A.goals.filter (fun g => g.priority == .critical)

def requiredGoals (A : Architecture) : List Goal :=
  A.goals.filter (fun g => g.priority != .optional)

def goalsSatisfied (goals : List Goal) (o : DesignOption) : Bool :=
  goals.all (fun g => optionSatisfies o g.id)

def optionFullyAligned (S : TradeStudy) (o : DesignOption) : Bool :=
  goalsSatisfied S.architecture.goals o

def optionRequiredAligned (S : TradeStudy) (o : DesignOption) : Bool :=
  goalsSatisfied (requiredGoals S.architecture) o

def optionCriticalAligned (S : TradeStudy) (o : DesignOption) : Bool :=
  goalsSatisfied (criticalGoals S.architecture) o

def chosenFullyAligned (S : TradeStudy) : Bool :=
  match chosenOption S with
  | none => false
  | some o => optionFullyAligned S o

def chosenRequiredAligned (S : TradeStudy) : Bool :=
  match chosenOption S with
  | none => false
  | some o => optionRequiredAligned S o

def chosenCriticalAligned (S : TradeStudy) : Bool :=
  match chosenOption S with
  | none => false
  | some o => optionCriticalAligned S o

/-- Declared goal IDs not satisfied by option `o`. See `mem_sacrificedGoals_iff`. -/
def sacrificedGoals (S : TradeStudy) (o : DesignOption) : List Id :=
  (S.architecture.goals.filter (fun g => !optionSatisfies o g.id)).map Goal.id

/-- Some explored option satisfies goal `gid`. -/
def achievable (S : TradeStudy) (gid : Id) : Bool :=
  S.options.any (fun o => optionSatisfies o gid)

/-- Some explored option satisfies both goal IDs. -/
def compatible (S : TradeStudy) (gid hid : Id) : Bool :=
  S.options.any (fun o => optionSatisfies o gid && optionSatisfies o hid)

/-- No explored option satisfies `gid`. -/
def infeasibleGoal (S : TradeStudy) (gid : Id) : Bool :=
  !achievable S gid

/-- Both goals are individually achievable, but no explored option achieves both. -/
def forcedTradeoff (S : TradeStudy) (gid hid : Id) : Bool :=
  achievable S gid && achievable S hid && !compatible S gid hid

/-- Under the explored options, `better` Pareto-dominates `worse`: for every
declared goal, if `worse` satisfies it then `better` does, and `better`
satisfies at least one declared goal that `worse` does not. Entries in an
option's unvalidated `satisfies` list that name undeclared goals are ignored. -/
def dominates (S : TradeStudy) (better worse : DesignOption) : Bool :=
  S.architecture.goals.all
    (fun g => !optionSatisfies worse g.id || optionSatisfies better g.id) &&
  S.architecture.goals.any
    (fun g => optionSatisfies better g.id && !optionSatisfies worse g.id)

/-- Options in `S.options` that Pareto-dominate the chosen option. Strict
dominance is irreflexive, so the chosen option itself cannot appear. We do not
filter by ID: an option sharing the chosen ID can still be reported (though
duplicate option IDs are rejected by `tradeStudyWellFormed`). See
`mem_chosenDominatedBy_iff`. -/
def chosenDominatedBy (S : TradeStudy) : List Id :=
  match chosenOption S with
  | none => []
  | some chosen =>
      (S.options.filter (fun o => dominates S o chosen)).map DesignOption.id

def SatisfiesGoal (o : DesignOption) (gid : Id) : Prop :=
  gid ∈ o.satisfies

def OptionSatisfiesAll (goals : List Goal) (o : DesignOption) : Prop :=
  ∀ g ∈ goals, g.id ∈ o.satisfies

def OptionFullyAligned (S : TradeStudy) (o : DesignOption) : Prop :=
  OptionSatisfiesAll S.architecture.goals o

def OptionRequiredAligned (S : TradeStudy) (o : DesignOption) : Prop :=
  OptionSatisfiesAll (requiredGoals S.architecture) o

def OptionCriticalAligned (S : TradeStudy) (o : DesignOption) : Prop :=
  OptionSatisfiesAll (criticalGoals S.architecture) o

def ChosenFullyAligned (S : TradeStudy) : Prop :=
  ∃ o ∈ S.options, chosenOption S = some o ∧ OptionFullyAligned S o

def ChosenRequiredAligned (S : TradeStudy) : Prop :=
  ∃ o ∈ S.options, chosenOption S = some o ∧ OptionRequiredAligned S o

def ChosenCriticalAligned (S : TradeStudy) : Prop :=
  ∃ o ∈ S.options, chosenOption S = some o ∧ OptionCriticalAligned S o

def Achievable (S : TradeStudy) (gid : Id) : Prop :=
  ∃ o ∈ S.options, gid ∈ o.satisfies

def Compatible (S : TradeStudy) (gid hid : Id) : Prop :=
  ∃ o ∈ S.options, gid ∈ o.satisfies ∧ hid ∈ o.satisfies

def Infeasible (S : TradeStudy) (gid : Id) : Prop :=
  ¬ Achievable S gid

def ForcedTradeoff (S : TradeStudy) (gid hid : Id) : Prop :=
  Achievable S gid ∧ Achievable S hid ∧ ¬ Compatible S gid hid

def Dominates (S : TradeStudy) (better worse : DesignOption) : Prop :=
  (∀ g ∈ S.architecture.goals, g.id ∈ worse.satisfies → g.id ∈ better.satisfies) ∧
  (∃ g ∈ S.architecture.goals, g.id ∈ better.satisfies ∧ g.id ∉ worse.satisfies)

theorem goalsSatisfied_eq_true_iff (goals : List Goal) (o : DesignOption) :
    goalsSatisfied goals o = true ↔ OptionSatisfiesAll goals o := by
  unfold goalsSatisfied OptionSatisfiesAll
  rw [List.all_eq_true]
  constructor
  · intro h g hg
    have hg' := h g hg
    unfold optionSatisfies at hg'
    exact List.contains_iff_mem.1 hg'
  · intro h g hg
    unfold optionSatisfies
    exact List.contains_iff_mem.2 (h g hg)

theorem optionFullyAligned_eq_true_iff (S : TradeStudy) (o : DesignOption) :
    optionFullyAligned S o = true ↔ OptionFullyAligned S o :=
  goalsSatisfied_eq_true_iff _ _

theorem optionRequiredAligned_eq_true_iff (S : TradeStudy) (o : DesignOption) :
    optionRequiredAligned S o = true ↔ OptionRequiredAligned S o :=
  goalsSatisfied_eq_true_iff _ _

theorem optionCriticalAligned_eq_true_iff (S : TradeStudy) (o : DesignOption) :
    optionCriticalAligned S o = true ↔ OptionCriticalAligned S o :=
  goalsSatisfied_eq_true_iff _ _

theorem achievable_eq_true_iff (S : TradeStudy) (gid : Id) :
    achievable S gid = true ↔ Achievable S gid := by
  unfold achievable Achievable optionSatisfies
  rw [List.any_eq_true]
  constructor
  · rintro ⟨o, ho, hsat⟩
    exact ⟨o, ho, List.contains_iff_mem.1 hsat⟩
  · rintro ⟨o, ho, hsat⟩
    exact ⟨o, ho, List.contains_iff_mem.2 hsat⟩

theorem infeasibleGoal_eq_true_iff (S : TradeStudy) (gid : Id) :
    infeasibleGoal S gid = true ↔ Infeasible S gid := by
  unfold infeasibleGoal Infeasible
  constructor
  · intro h ha
    have ha' : achievable S gid = true := (achievable_eq_true_iff S gid).2 ha
    rw [ha'] at h
    simp at h
  · intro h
    cases ha : achievable S gid with
    | false => rfl
    | true => exact absurd ((achievable_eq_true_iff S gid).1 ha) h

theorem compatible_eq_true_iff (S : TradeStudy) (gid hid : Id) :
    compatible S gid hid = true ↔ Compatible S gid hid := by
  unfold compatible Compatible optionSatisfies
  rw [List.any_eq_true]
  constructor
  · rintro ⟨o, ho, hand⟩
    rw [Bool.and_eq_true] at hand
    exact ⟨o, ho, List.contains_iff_mem.1 hand.1, List.contains_iff_mem.1 hand.2⟩
  · rintro ⟨o, ho, hg, hh⟩
    refine ⟨o, ho, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨List.contains_iff_mem.2 hg, List.contains_iff_mem.2 hh⟩

theorem forcedTradeoff_eq_true_iff (S : TradeStudy) (gid hid : Id) :
    forcedTradeoff S gid hid = true ↔ ForcedTradeoff S gid hid := by
  unfold forcedTradeoff ForcedTradeoff
  rw [Bool.and_eq_true, Bool.and_eq_true, achievable_eq_true_iff, achievable_eq_true_iff]
  constructor
  · rintro ⟨⟨hg, hh⟩, hnc⟩
    refine ⟨hg, hh, ?_⟩
    intro hc
    have hct : compatible S gid hid = true := (compatible_eq_true_iff S gid hid).2 hc
    rw [hct] at hnc
    simp at hnc
  · rintro ⟨hg, hh, hnc⟩
    refine ⟨⟨hg, hh⟩, ?_⟩
    cases hc : compatible S gid hid with
    | false => rfl
    | true => exact absurd ((compatible_eq_true_iff S gid hid).1 hc) hnc

theorem dominates_eq_true_iff (S : TradeStudy) (better worse : DesignOption) :
    dominates S better worse = true ↔ Dominates S better worse := by
  unfold dominates Dominates optionSatisfies
  rw [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hall, g, hg, hstrict⟩
    rw [Bool.and_eq_true] at hstrict
    refine ⟨?_, ⟨g, hg, ?_, ?_⟩⟩
    · intro g' hg' hw
      have h := hall g' hg'
      have hwb : worse.satisfies.contains g'.id = true := List.contains_iff_mem.2 hw
      simp only [hwb, Bool.not_true, Bool.false_or] at h
      exact List.contains_iff_mem.1 h
    · exact List.contains_iff_mem.1 hstrict.1
    · intro hmem
      have hwb : worse.satisfies.contains g.id = true := List.contains_iff_mem.2 hmem
      rw [hwb] at hstrict
      simp at hstrict
  · rintro ⟨hkeep, g, hg, hbetter, hnotworse⟩
    refine ⟨?_, ⟨g, hg, ?_⟩⟩
    · intro g' hg'
      cases hw : worse.satisfies.contains g'.id with
      | false => simp
      | true =>
        have hmem := List.contains_iff_mem.1 hw
        have hb : better.satisfies.contains g'.id = true :=
          List.contains_iff_mem.2 (hkeep g' hg' hmem)
        rw [Bool.not_true, Bool.false_or]
        exact hb
    · rw [Bool.and_eq_true]
      refine ⟨List.contains_iff_mem.2 hbetter, ?_⟩
      cases hw : worse.satisfies.contains g.id with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.1 hw) hnotworse

theorem chosenFullyAligned_iff {S : TradeStudy} {o : DesignOption}
    (h : chosenOption S = some o) :
    chosenFullyAligned S = true ↔ OptionFullyAligned S o := by
  unfold chosenFullyAligned
  rw [h]
  exact optionFullyAligned_eq_true_iff S o

theorem chosenRequiredAligned_iff {S : TradeStudy} {o : DesignOption}
    (h : chosenOption S = some o) :
    chosenRequiredAligned S = true ↔ OptionRequiredAligned S o := by
  unfold chosenRequiredAligned
  rw [h]
  exact optionRequiredAligned_eq_true_iff S o

theorem chosenCriticalAligned_iff {S : TradeStudy} {o : DesignOption}
    (h : chosenOption S = some o) :
    chosenCriticalAligned S = true ↔ OptionCriticalAligned S o := by
  unfold chosenCriticalAligned
  rw [h]
  exact optionCriticalAligned_eq_true_iff S o

theorem chosenFullyAligned_iff_exists (S : TradeStudy) :
    chosenFullyAligned S = true ↔ ChosenFullyAligned S := by
  unfold chosenFullyAligned ChosenFullyAligned
  cases hc : S.chosen with
  | none => simp [chosenOption, hc]
  | some oid =>
    cases hopt : optionById S oid with
    | none => simp [chosenOption, hc, hopt]
    | some o =>
      have hchosen : chosenOption S = some o := by simp [chosenOption, hc, hopt]
      rw [hchosen, optionFullyAligned_eq_true_iff]
      constructor
      · intro hal
        exact ⟨o, List.mem_of_find?_eq_some hopt, rfl, hal⟩
      · rintro ⟨o', _, hEq, hal⟩
        cases hEq
        exact hal

theorem chosenRequiredAligned_iff_exists (S : TradeStudy) :
    chosenRequiredAligned S = true ↔ ChosenRequiredAligned S := by
  unfold chosenRequiredAligned ChosenRequiredAligned
  cases hc : S.chosen with
  | none => simp [chosenOption, hc]
  | some oid =>
    cases hopt : optionById S oid with
    | none => simp [chosenOption, hc, hopt]
    | some o =>
      have hchosen : chosenOption S = some o := by simp [chosenOption, hc, hopt]
      rw [hchosen, optionRequiredAligned_eq_true_iff]
      constructor
      · intro hal
        exact ⟨o, List.mem_of_find?_eq_some hopt, rfl, hal⟩
      · rintro ⟨o', _, hEq, hal⟩
        cases hEq
        exact hal

theorem chosenCriticalAligned_iff_exists (S : TradeStudy) :
    chosenCriticalAligned S = true ↔ ChosenCriticalAligned S := by
  unfold chosenCriticalAligned ChosenCriticalAligned
  cases hc : S.chosen with
  | none => simp [chosenOption, hc]
  | some oid =>
    cases hopt : optionById S oid with
    | none => simp [chosenOption, hc, hopt]
    | some o =>
      have hchosen : chosenOption S = some o := by simp [chosenOption, hc, hopt]
      rw [hchosen, optionCriticalAligned_eq_true_iff]
      constructor
      · intro hal
        exact ⟨o, List.mem_of_find?_eq_some hopt, rfl, hal⟩
      · rintro ⟨o', _, hEq, hal⟩
        cases hEq
        exact hal

/-- `chosen` is an explored option that resolves as the chosen option. -/
theorem mem_options_of_chosenOption {S : TradeStudy} {o : DesignOption}
    (h : chosenOption S = some o) : o ∈ S.options := by
  unfold chosenOption at h
  split at h
  · cases h
  · rename_i oid
    unfold optionById at h
    exact List.mem_of_find?_eq_some h

/-- Declarative meaning of `oid ∈ chosenDominatedBy S`: some explored option
with ID `oid` strictly Pareto-dominates the resolved chosen option. -/
def ChosenDominatedBy (S : TradeStudy) (oid : Id) : Prop :=
  ∃ chosen ∈ S.options, chosenOption S = some chosen ∧
    ∃ o ∈ S.options, o.id = oid ∧ Dominates S o chosen

theorem mem_chosenDominatedBy_iff (S : TradeStudy) (oid : Id) :
    oid ∈ chosenDominatedBy S ↔ ChosenDominatedBy S oid := by
  unfold chosenDominatedBy ChosenDominatedBy
  cases hc : chosenOption S with
  | none => simp
  | some chosen =>
    have hchosenMem : chosen ∈ S.options := mem_options_of_chosenOption hc
    simp only [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨o, ⟨ho, hdom⟩, rfl⟩
      exact ⟨chosen, hchosenMem, rfl, o, ho, rfl,
        (dominates_eq_true_iff S o chosen).1 hdom⟩
    · rintro ⟨chosen', hchosen'Mem, hEq, o, ho, rfl, hdom⟩
      cases hEq
      exact ⟨o, ⟨ho, (dominates_eq_true_iff S o chosen).2 hdom⟩, rfl⟩

/-- Declarative meaning of `gid ∈ sacrificedGoals S o`: a declared goal with ID
`gid` is not in `o.satisfies`. -/
def SacrificedBy (S : TradeStudy) (o : DesignOption) (gid : Id) : Prop :=
  ∃ g ∈ S.architecture.goals, g.id = gid ∧ g.id ∉ o.satisfies

theorem mem_sacrificedGoals_iff (S : TradeStudy) (o : DesignOption) (gid : Id) :
    gid ∈ sacrificedGoals S o ↔ SacrificedBy S o gid := by
  unfold sacrificedGoals SacrificedBy optionSatisfies
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨g, ⟨hg, hnot⟩, rfl⟩
    refine ⟨g, hg, rfl, ?_⟩
    intro hmem
    have hc : o.satisfies.contains g.id = true := List.contains_iff_mem.2 hmem
    rw [hc] at hnot
    simp at hnot
  · rintro ⟨g, hg, rfl, hnot⟩
    refine ⟨g, ⟨hg, ?_⟩, rfl⟩
    cases hc : o.satisfies.contains g.id with
    | false => rfl
    | true => exact absurd (List.contains_iff_mem.1 hc) hnot

/-- Declarative meaning for the chosen option's sacrificed goals: a declared
goal is not satisfied by the resolved chosen option. -/
def SacrificedByChosen (S : TradeStudy) (gid : Id) : Prop :=
  ∃ chosen ∈ S.options, chosenOption S = some chosen ∧ SacrificedBy S chosen gid

end Architecture
