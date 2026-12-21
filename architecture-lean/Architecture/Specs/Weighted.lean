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


theorem partialScoreFor_eq_iff (S : TradeStudy) (oid gid : Id)
    (o : Option PartialScore) :
    partialScoreFor S oid gid = o ↔ PartialScoreLookup S oid gid o := by
  unfold partialScoreFor PartialScoreLookup
  cases hwo : weightedOptionFor S oid with
  | none =>
      have hnone : WeightedOptionLookup S oid none :=
        (weightedOptionFor_eq_iff S oid none).1 hwo
      cases o with
      | none =>
          constructor
          · intro _; exact Or.inl hnone
          · intro _; rfl
      | some sc =>
          constructor
          · intro h; simp at h
          · rintro ⟨wo, hfw, _⟩
            have heq := (weightedOptionFor_eq_iff S oid (some wo)).2 hfw
            rw [hwo] at heq
            simp at heq
  | some wo =>
      have hsome : WeightedOptionLookup S oid (some wo) :=
        (weightedOptionFor_eq_iff S oid (some wo)).1 hwo
      cases hsc : wo.scores.find? (fun sc => sc.goal == gid) with
      | none =>
          have hnoneRaw := (find?_eq_none_iff_firstMatch
            (p := fun sc : PartialScore => sc.goal == gid)
            (l := wo.scores)).1 hsc
          have hnoneScore : FirstMatch (fun x : PartialScore => x.goal = gid)
              wo.scores none := by simpa [beq_iff_eq] using hnoneRaw
          cases o with
          | none =>
              constructor
              · intro _; exact Or.inr ⟨wo, hsome, hnoneScore⟩
              · intro _; simp [hsc]
          | some sc =>
              constructor
              · intro h; simp [hsc] at h
              · rintro ⟨wo', hfw', hscore'⟩
                have heq := firstWhere_unique hfw' hsome
                subst heq
                exact absurd hscore'.1 (hnoneScore _ (firstWhere_mem hscore'))
      | some sc0 =>
          have hscoreRaw := (find?_eq_some_iff_firstWhere
            (p := fun sc : PartialScore => sc.goal == gid)
            (l := wo.scores) (a := sc0)).1 hsc
          have hscore : FirstWhere (fun x : PartialScore => x.goal = gid)
              wo.scores sc0 := by simpa [beq_iff_eq] using hscoreRaw
          cases o with
          | none =>
              constructor
              · intro h; simp [hsc] at h
              · intro h
                rcases h with hn | ⟨wo', hfw', hnoneScore⟩
                · have heq := (weightedOptionFor_eq_iff S oid none).2 hn
                  rw [hwo] at heq
                  simp at heq
                · have heq := firstWhere_unique hfw' hsome
                  subst heq
                  exact absurd hscore.1 (hnoneScore sc0 (firstWhere_mem hscore))
          | some sc =>
              constructor
              · intro h
                simp only [hsc, Option.some.injEq] at h
                subst h
                exact ⟨wo, hsome, hscore⟩
              · rintro ⟨wo', hfw', hscore'⟩
                have heq := firstWhere_unique hfw' hsome
                subst heq
                have hscEq := firstWhere_unique hscore' hscore
                subst hscEq
                simp [hsc]

end Architecture

namespace Architecture

theorem goalWeightLookup_functional {S : TradeStudy} {gid : Id} {o1 o2 : Option Nat}
    (h1 : GoalWeightLookup S gid o1) (h2 : GoalWeightLookup S gid o2) : o1 = o2 := by
  cases o1 with
  | none =>
      cases o2 with
      | none => rfl
      | some n2 =>
          rcases h2 with ⟨w2, f2, _⟩
          have hmem := firstWhere_mem f2
          exact absurd f2.1 (h1 w2 hmem)
  | some n1 =>
      cases o2 with
      | none =>
          rcases h1 with ⟨w1, f1, _⟩
          exact absurd f1.1 (h2 w1 (firstWhere_mem f1))
      | some n2 =>
          rcases h1 with ⟨w1, f1, v1⟩
          rcases h2 with ⟨w2, f2, v2⟩
          have hw := firstWhere_unique f1 f2
          subst hw
          exact congrArg some (v1.symm.trans v2)

theorem partialScoreLookup_functional {S : TradeStudy} {oid gid : Id}
    {o1 o2 : Option PartialScore}
    (h1 : PartialScoreLookup S oid gid o1)
    (h2 : PartialScoreLookup S oid gid o2) : o1 = o2 := by
  cases o1 with
  | none =>
      cases o2 with
      | none => rfl
      | some sc2 =>
          rcases h2 with ⟨wo2, fwo2, fsc2⟩
          rcases h1 with hnoneWo | ⟨wo1, fwo1, hnoneSc⟩
          · exact absurd fwo2.1 (hnoneWo wo2 (firstWhere_mem fwo2))
          · have hwo := firstWhere_unique fwo1 fwo2
            subst hwo
            exact absurd fsc2.1 (hnoneSc sc2 (firstWhere_mem fsc2))
  | some sc1 =>
      cases o2 with
      | none =>
          rcases h1 with ⟨wo1, fwo1, fsc1⟩
          rcases h2 with hnoneWo | ⟨wo2, fwo2, hnoneSc⟩
          · exact absurd fwo1.1 (hnoneWo wo1 (firstWhere_mem fwo1))
          · have hwo := firstWhere_unique fwo1 fwo2
            subst hwo
            exact absurd fsc1.1 (hnoneSc sc1 (firstWhere_mem fsc1))
      | some sc2 =>
          rcases h1 with ⟨wo1, fwo1, fsc1⟩
          rcases h2 with ⟨wo2, fwo2, fsc2⟩
          have hwo := firstWhere_unique fwo1 fwo2
          subst hwo
          have hsc := firstWhere_unique fsc1 fsc2
          subst hsc
          rfl

theorem goalWeightLookup_exists (S : TradeStudy) (gid : Id) :
    ∃ w, GoalWeightLookup S gid w ∧
      goalWeightFor S gid = match w with | some n => n | none => 0 := by
  have hv := (goalWeightFor_eq_iff S gid (goalWeightFor S gid)).1 rfl
  rcases hv with hsome | ⟨hnone, hn0⟩
  · exact ⟨some (goalWeightFor S gid), hsome, rfl⟩
  · exact ⟨none, hnone, hn0⟩

theorem partialScoreLookup_self (S : TradeStudy) (oid gid : Id) :
    PartialScoreLookup S oid gid (partialScoreFor S oid gid) :=
  (partialScoreFor_eq_iff S oid gid (partialScoreFor S oid gid)).1 rfl

theorem lowerTerm_computed_spec (S : TradeStudy) (oid : Id) (g : Goal) :
    LowerTermSpec S oid g.id
      (match partialScoreFor S oid g.id with
       | none => 0
       | some score => score.low * goalWeightFor S g.id) := by
  rcases goalWeightLookup_exists S g.id with ⟨w, hw, hweq⟩
  refine ⟨w, partialScoreFor S oid g.id, hw, partialScoreLookup_self S oid g.id, ?_⟩
  cases w with
  | none =>
      cases hps : partialScoreFor S oid g.id <;> simp [hweq, hps]
  | some n =>
      cases hps : partialScoreFor S oid g.id with
      | none => simp [hps]
      | some sc => simp [hps, hweq]

theorem upperTerm_computed_spec (S : TradeStudy) (oid : Id) (g : Goal) :
    UpperTermSpec S oid g.id
      (match partialScoreFor S oid g.id with
       | none => 0
       | some score => score.high * goalWeightFor S g.id) := by
  rcases goalWeightLookup_exists S g.id with ⟨w, hw, hweq⟩
  refine ⟨w, partialScoreFor S oid g.id, hw, partialScoreLookup_self S oid g.id, ?_⟩
  cases w with
  | none =>
      cases hps : partialScoreFor S oid g.id <;> simp [hweq, hps]
  | some n =>
      cases hps : partialScoreFor S oid g.id with
      | none => simp [hps]
      | some sc => simp [hps, hweq]

theorem lowerTermSpec_functional {S : TradeStudy} {oid gid : Id} {t1 t2 : Nat}
    (h1 : LowerTermSpec S oid gid t1) (h2 : LowerTermSpec S oid gid t2) : t1 = t2 := by
  rcases h1 with ⟨w1, p1, hw1, hp1, rfl⟩
  rcases h2 with ⟨w2, p2, hw2, hp2, h2eq⟩
  have hw := goalWeightLookup_functional hw1 hw2
  have hp := partialScoreLookup_functional hp1 hp2
  subst hw; subst hp
  exact h2eq.symm

theorem upperTermSpec_functional {S : TradeStudy} {oid gid : Id} {t1 t2 : Nat}
    (h1 : UpperTermSpec S oid gid t1) (h2 : UpperTermSpec S oid gid t2) : t1 = t2 := by
  rcases h1 with ⟨w1, p1, hw1, hp1, rfl⟩
  rcases h2 with ⟨w2, p2, hw2, hp2, h2eq⟩
  have hw := goalWeightLookup_functional hw1 hw2
  have hp := partialScoreLookup_functional hp1 hp2
  subst hw; subst hp
  exact h2eq.symm

theorem utilityLower_eq_iff (S : TradeStudy) (oid : Id) (n : Nat) :
    utilityLower S oid = n ↔ UtilityLowerValueSpec S oid n := by
  unfold utilityLower UtilityLowerValueSpec
  suffices h : ∀ (gs : List Goal) (n : Nat),
      (gs.map (fun g =>
        match partialScoreFor S oid g.id with
        | none => 0
        | some score => score.low * goalWeightFor S g.id)).sum = n ↔
        UtilityLowerSpec S oid gs n from h S.architecture.goals n
  intro gs
  induction gs with
  | nil =>
      intro n
      constructor
      · intro hn
        rw [← hn]
        exact UtilityLowerSpec.nil
      · intro hs
        cases hs
        rfl
  | cons g gs ih =>
      intro n
      simp only [List.map_cons, List.sum_cons]
      let term := match partialScoreFor S oid g.id with
        | none => 0
        | some score => score.low * goalWeightFor S g.id
      let rest := (gs.map (fun g =>
        match partialScoreFor S oid g.id with
        | none => 0
        | some score => score.low * goalWeightFor S g.id)).sum
      constructor
      · intro hsum
        have hgs : UtilityLowerSpec S oid gs rest := (ih rest).1 rfl
        have hterm : LowerTermSpec S oid g.id term := lowerTerm_computed_spec S oid g
        have hcons : UtilityLowerSpec S oid (g :: gs) (term + rest) :=
          UtilityLowerSpec.cons hterm hgs
        rw [← hsum]
        exact hcons
      · intro hspec
        cases hspec with
        | @cons g0 gs0 term0 rest0 hterm hrest =>
            have hcomp : LowerTermSpec S oid g.id term := lowerTerm_computed_spec S oid g
            have hteq : term = term0 := lowerTermSpec_functional hcomp hterm
            have hreq : rest = rest0 := (ih rest0).2 hrest
            change term + rest = term0 + rest0
            rw [hteq, hreq]

theorem utilityUpper_eq_iff (S : TradeStudy) (oid : Id) (n : Nat) :
    utilityUpper S oid = n ↔ UtilityUpperValueSpec S oid n := by
  unfold utilityUpper UtilityUpperValueSpec
  suffices h : ∀ (gs : List Goal) (n : Nat),
      (gs.map (fun g =>
        match partialScoreFor S oid g.id with
        | none => 0
        | some score => score.high * goalWeightFor S g.id)).sum = n ↔
        UtilityUpperSpec S oid gs n from h S.architecture.goals n
  intro gs
  induction gs with
  | nil =>
      intro n
      constructor
      · intro hn
        rw [← hn]
        exact UtilityUpperSpec.nil
      · intro hs
        cases hs
        rfl
  | cons g gs ih =>
      intro n
      simp only [List.map_cons, List.sum_cons]
      let term := match partialScoreFor S oid g.id with
        | none => 0
        | some score => score.high * goalWeightFor S g.id
      let rest := (gs.map (fun g =>
        match partialScoreFor S oid g.id with
        | none => 0
        | some score => score.high * goalWeightFor S g.id)).sum
      constructor
      · intro hsum
        have hgs : UtilityUpperSpec S oid gs rest := (ih rest).1 rfl
        have hterm : UpperTermSpec S oid g.id term := upperTerm_computed_spec S oid g
        have hcons : UtilityUpperSpec S oid (g :: gs) (term + rest) :=
          UtilityUpperSpec.cons hterm hgs
        rw [← hsum]
        exact hcons
      · intro hspec
        cases hspec with
        | @cons g0 gs0 term0 rest0 hterm hrest =>
            have hcomp : UpperTermSpec S oid g.id term := upperTerm_computed_spec S oid g
            have hteq : term = term0 := upperTermSpec_functional hcomp hterm
            have hreq : rest = rest0 := (ih rest0).2 hrest
            change term + rest = term0 + rest0
            rw [hteq, hreq]

end Architecture

namespace Architecture

theorem utilityLowerValueSpec_unique {S : TradeStudy} {oid : Id} {n1 n2 : Nat}
    (h1 : UtilityLowerValueSpec S oid n1) (h2 : UtilityLowerValueSpec S oid n2) :
    n1 = n2 := by
  have e1 := (utilityLower_eq_iff S oid n1).2 h1
  have e2 := (utilityLower_eq_iff S oid n2).2 h2
  exact e1.symm.trans e2

theorem utilityUpperValueSpec_unique {S : TradeStudy} {oid : Id} {n1 n2 : Nat}
    (h1 : UtilityUpperValueSpec S oid n1) (h2 : UtilityUpperValueSpec S oid n2) :
    n1 = n2 := by
  have e1 := (utilityUpper_eq_iff S oid n1).2 h1
  have e2 := (utilityUpper_eq_iff S oid n2).2 h2
  exact e1.symm.trans e2

theorem robustlyDominates_eq_true_iff (S : TradeStudy) (better worse : Id) :
    robustlyDominates S better worse = true ↔
      RobustlyDominatesSpec S better worse := by
  unfold robustlyDominates RobustlyDominatesSpec
  constructor
  · intro h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨hne, hge⟩, hgt⟩
    refine ⟨hne, utilityLower S better, utilityUpper S better,
      utilityLower S worse, utilityUpper S worse, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (utilityLower_eq_iff S better _).1 rfl
    · exact (utilityUpper_eq_iff S better _).1 rfl
    · exact (utilityLower_eq_iff S worse _).1 rfl
    · exact (utilityUpper_eq_iff S worse _).1 rfl
    · simpa using hge
    · simpa using hgt
  · rintro ⟨hne, bl, bu, wl, wu, hbl, hbu, hwl, hwu, hge, hgt⟩
    have ebl := (utilityLower_eq_iff S better bl).2 hbl
    have ebu := (utilityUpper_eq_iff S better bu).2 hbu
    have ewl := (utilityLower_eq_iff S worse wl).2 hwl
    have ewu := (utilityUpper_eq_iff S worse wu).2 hwu
    simp only [ebl, ebu, ewl, ewu]
    simp [bne_iff_ne, hne, hge, hgt]

end Architecture

namespace Architecture

def ChosenOptionSpec (S : TradeStudy) : Option DesignOption → Prop
  | none =>
      S.chosen = none ∨
        ∃ oid, S.chosen = some oid ∧
          FirstMatch (fun o : DesignOption => o.id = oid) S.options none
  | some chosen =>
      ∃ oid, S.chosen = some oid ∧
        FirstWhere (fun o : DesignOption => o.id = oid) S.options chosen

theorem chosenOption_eq_iff (S : TradeStudy) (o : Option DesignOption) :
    chosenOption S = o ↔ ChosenOptionSpec S o := by
  unfold chosenOption ChosenOptionSpec
  cases hc : S.chosen with
  | none =>
      cases o with
      | none => simp [hc]
      | some chosen =>
          constructor
          · intro h; simp [hc] at h
          · rintro (h | ⟨oid, hsome, _⟩) <;> simp_all
  | some oid =>
      cases o with
      | none =>
          unfold optionById
          rw [find?_eq_none_iff_firstMatch]
          constructor
          · intro h
            right
            exact ⟨oid, rfl, by simpa [FirstMatch, beq_iff_eq] using h⟩
          · intro h
            rcases h with hnone | ⟨oid', hsome, hfm⟩
            · simp [hc] at hnone
            · have hoid : oid' = oid := by simpa [hc] using hsome.symm
              subst hoid
              exact (by simpa [FirstMatch, beq_iff_eq] using hfm)
      | some chosen =>
          unfold optionById
          rw [find?_eq_some_iff_firstWhere]
          constructor
          · intro h
            exact ⟨oid, rfl, by simpa [FirstWhere, beq_iff_eq] using h⟩
          · rintro ⟨oid', hsome, hfw⟩
            have hoid : oid' = oid := by simpa [hc] using hsome.symm
            subst hoid
            simpa [FirstWhere, beq_iff_eq] using hfw

theorem mem_weightedChosenDominatedBy_iff (S : TradeStudy) (oid : Id) :
    oid ∈ weightedChosenDominatedBy S ↔
      ∃ chosen : DesignOption, ChosenOptionSpec S (some chosen) ∧
        ∃ o ∈ S.options, o.id = oid ∧
          RobustlyDominatesSpec S o.id chosen.id := by
  unfold weightedChosenDominatedBy
  cases hc : chosenOption S with
  | none =>
      simp only [hc]
      constructor
      · intro h; simp at h
      · rintro ⟨chosen, hspec, o, ho, hid, hdom⟩
        have heq := (chosenOption_eq_iff S (some chosen)).2 hspec
        rw [hc] at heq
        simp at heq
  | some chosen =>
      simp only [hc]
      rw [List.mem_map]
      constructor
      · rintro ⟨o, ho, rfl⟩
        rw [List.mem_filter] at ho
        refine ⟨chosen, (chosenOption_eq_iff S (some chosen)).1 hc,
          o, ho.1, rfl, ?_⟩
        exact (robustlyDominates_eq_true_iff S o.id chosen.id).1 ho.2
      · rintro ⟨chosen', hspec, o, ho, hid, hdom⟩
        have heq := (chosenOption_eq_iff S (some chosen')).2 hspec
        rw [hc] at heq
        have hch := Option.some.inj heq
        subst hch
        refine ⟨o, ?_, hid⟩
        rw [List.mem_filter]
        exact ⟨ho, (robustlyDominates_eq_true_iff S o.id chosen.id).2 hdom⟩

theorem mem_weightedFrontier_iff (S : TradeStudy) (oid : Id) :
    oid ∈ weightedFrontier S ↔
      ∃ o ∈ S.options, o.id = oid ∧
        ∀ other ∈ S.options, ¬ RobustlyDominatesSpec S other.id o.id := by
  unfold weightedFrontier
  rw [List.mem_map]
  constructor
  · rintro ⟨o, ho, rfl⟩
    rw [List.mem_filter] at ho
    refine ⟨o, ho.1, rfl, ?_⟩
    intro other hother hdom
    have hbool := (robustlyDominates_eq_true_iff S other.id o.id).2 hdom
    have hany : (S.options.any (fun other => robustlyDominates S other.id o.id)) = true := by
      rw [List.any_eq_true]
      exact ⟨other, hother, hbool⟩
    have hfalse : (!(true)) = true := by simpa [hany] using ho.2
    simp at hfalse
  · rintro ⟨o, ho, rfl, hno⟩
    refine ⟨o, ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨ho, ?_⟩
    cases hany : (S.options.any (fun other => robustlyDominates S other.id o.id)) with
    | false => simp
    | true =>
        exfalso
        rw [List.any_eq_true] at hany
        rcases hany with ⟨other, hother, hbool⟩
        exact hno other hother ((robustlyDominates_eq_true_iff S other.id o.id).1 hbool)

end Architecture
