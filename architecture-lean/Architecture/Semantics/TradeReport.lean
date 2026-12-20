import Std
import Lean.Data.Json
import Architecture.Semantics.Tradeoffs

namespace Architecture

open Lean

/-- Ordered distinct pairs `(g, h)` drawn from `goals`. Both orientations are
included; reports list symmetric pairs twice unless the consumer canonicalizes them. -/
def goalPairs (goals : List Goal) : List (Id × Id) :=
  goals.flatMap (fun g =>
    goals.filterMap (fun h => if g.id == h.id then none else some (g.id, h.id)))

/-- Goal pairs that are individually achievable but jointly unachievable in `S`. -/
def forcedTradeoffPairs (S : TradeStudy) : List (Id × Id) :=
  (goalPairs S.architecture.goals).filter (fun p => forcedTradeoff S p.1 p.2)

/-- Pairs of distinct critical goals that cannot be jointly satisfied by any explored option. -/
def criticalConflictPairs (S : TradeStudy) : List (Id × Id) :=
  (goalPairs (criticalGoals S.architecture)).filter (fun p => forcedTradeoff S p.1 p.2)

/-- Goals that no explored option achieves. -/
def infeasibleGoalIds (S : TradeStudy) : List Id :=
  (S.architecture.goals.filter (fun g => infeasibleGoal S g.id)).map Goal.id

/-- Goals that the chosen option does not satisfy. Empty if no chosen option exists. -/
def sacrificedByChosen (S : TradeStudy) : List Id :=
  match chosenOption S with
  | none => []
  | some o => sacrificedGoals S o

structure TradeReport where
  chosen : Option Id
  hasChosenOption : Bool
  chosenFullyAligned : Bool
  chosenRequiredAligned : Bool
  chosenCriticalAligned : Bool
  chosenDominatedBy : List Id
  sacrificedGoals : List Id
  infeasibleGoals : List Id
  forcedTradeoffs : List (Id × Id)
  criticalConflicts : List (Id × Id)
  deriving DecidableEq, Repr, Inhabited, ToJson, FromJson

/-- Complete executable analysis of a finite trade study. -/
def analyzeTradeStudy (S : TradeStudy) : TradeReport where
  chosen := S.chosen
  hasChosenOption := (chosenOption S).isSome
  chosenFullyAligned := chosenFullyAligned S
  chosenRequiredAligned := chosenRequiredAligned S
  chosenCriticalAligned := chosenCriticalAligned S
  chosenDominatedBy := chosenDominatedBy S
  sacrificedGoals := sacrificedByChosen S
  infeasibleGoals := infeasibleGoalIds S
  forcedTradeoffs := forcedTradeoffPairs S
  criticalConflicts := criticalConflictPairs S

theorem mem_sacrificedByChosen_iff (S : TradeStudy) (gid : Id) :
    gid ∈ sacrificedByChosen S ↔ SacrificedByChosen S gid := by
  unfold sacrificedByChosen SacrificedByChosen
  cases hc : chosenOption S with
  | none => simp
  | some o =>
    simp only [mem_sacrificedGoals_iff]
    constructor
    · intro h
      exact ⟨o, mem_options_of_chosenOption hc, rfl, h⟩
    · rintro ⟨o', ho', hEq, h⟩
      cases hEq
      exact h

theorem mem_forcedTradeoffPairs_iff (S : TradeStudy) (gid hid : Id) :
    (gid, hid) ∈ forcedTradeoffPairs S ↔
      gid ∈ (S.architecture.goals.map Goal.id) ∧
      hid ∈ (S.architecture.goals.map Goal.id) ∧
      ForcedTradeoff S gid hid := by
  unfold forcedTradeoffPairs goalPairs
  rw [List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨hmem, hforced⟩
    rcases hmem with ⟨g, hg, hinner⟩
    rw [List.mem_filterMap] at hinner
    rcases hinner with ⟨h, hh, hpair⟩
    split at hpair
    · simp at hpair
    · simp only [Option.some.injEq, Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      refine ⟨?_, ?_, (forcedTradeoff_eq_true_iff S g.id h.id).1 hforced⟩
      · exact List.mem_map.2 ⟨g, hg, rfl⟩
      · exact List.mem_map.2 ⟨h, hh, rfl⟩
  · rintro ⟨hg, hh, hforced⟩
    rw [List.mem_map] at hg hh
    rcases hg with ⟨g, hg, rfl⟩
    rcases hh with ⟨h, hh, rfl⟩
    refine ⟨?_, (forcedTradeoff_eq_true_iff S g.id h.id).2 hforced⟩
    refine ⟨g, hg, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨h, hh, ?_⟩
    have hne : (g.id == h.id) = false := by
      -- if the goals had the same id, the forced trade-off would be impossible
      cases hbeq : (g.id == h.id) with
      | false => rfl
      | true =>
        exfalso
        have hids : g.id = h.id := beq_iff_eq.1 hbeq
        have hsingle : Compatible S g.id g.id := by
          rcases hforced.1 with ⟨o, ho, hsat⟩
          exact ⟨o, ho, hsat, hsat⟩
        exact hforced.2.2 (by simpa [hids] using hsingle)
    simp [hne]

theorem mem_criticalConflictPairs_iff (S : TradeStudy) (gid hid : Id) :
    (gid, hid) ∈ criticalConflictPairs S ↔
      (∃ g ∈ S.architecture.goals, g.id = gid ∧ g.priority = .critical) ∧
      (∃ h ∈ S.architecture.goals, h.id = hid ∧ h.priority = .critical) ∧
      ForcedTradeoff S gid hid := by
  unfold criticalConflictPairs goalPairs
  rw [List.mem_filter, List.mem_flatMap]
  constructor
  · rintro ⟨hmem, hforced⟩
    rcases hmem with ⟨g, hgcrit, hinner⟩
    rw [List.mem_filterMap] at hinner
    rcases hinner with ⟨h, hhcrit, hpair⟩
    split at hpair
    · simp at hpair
    · simp only [Option.some.injEq, Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      simp only [criticalGoals, List.mem_filter] at hgcrit hhcrit
      have hgcrit' : g.priority = .critical := beq_iff_eq.1 hgcrit.2
      have hhcrit' : h.priority = .critical := beq_iff_eq.1 hhcrit.2
      exact ⟨⟨g, hgcrit.1, rfl, hgcrit'⟩, ⟨h, hhcrit.1, rfl, hhcrit'⟩,
        (forcedTradeoff_eq_true_iff S g.id h.id).1 hforced⟩
  · rintro ⟨⟨g, hg, rfl, hgcrit⟩, ⟨h, hh, rfl, hhcrit⟩, hforced⟩
    have hgcritB : (g.priority == .critical) = true := beq_iff_eq.2 hgcrit
    have hhcritB : (h.priority == .critical) = true := beq_iff_eq.2 hhcrit
    refine ⟨?_, (forcedTradeoff_eq_true_iff S g.id h.id).2 hforced⟩
    refine ⟨g, List.mem_filter.2 ⟨hg, hgcritB⟩, ?_⟩
    rw [List.mem_filterMap]
    refine ⟨h, List.mem_filter.2 ⟨hh, hhcritB⟩, ?_⟩
    have hne : (g.id == h.id) = false := by
      cases hbeq : (g.id == h.id) with
      | false => rfl
      | true =>
        exfalso
        have hids : g.id = h.id := beq_iff_eq.1 hbeq
        have hsingle : Compatible S g.id g.id := by
          rcases hforced.1 with ⟨o, ho, hsat⟩
          exact ⟨o, ho, hsat, hsat⟩
        exact hforced.2.2 (by simpa [hids] using hsingle)
    simp [hne]

end Architecture
