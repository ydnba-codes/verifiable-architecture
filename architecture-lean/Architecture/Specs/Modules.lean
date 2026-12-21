import Architecture.Semantics.Modules
import Architecture.Specs.Common

namespace Architecture

/-- Layer assigned to a module by the first matching assignment. -/
def ModuleLayerLookup (A : Architecture) (m : Id) : Option Id → Prop
  | some l =>
      ∃ ml : ModuleLayer,
        FirstWhere (fun x : ModuleLayer => x.module_ = m) A.moduleLayers ml ∧
          ml.layer = l
  | none =>
      FirstMatch (fun x : ModuleLayer => x.module_ = m) A.moduleLayers none

/-- Rank of a declared layer by the first matching declaration. -/
def LayerRankLookup (A : Architecture) (l : Id) : Option Nat → Prop
  | some r =>
      ∃ layer : Layer,
        FirstWhere (fun x : Layer => x.id = l) A.layers layer ∧
          layer.rank = r
  | none =>
      FirstMatch (fun x : Layer => x.id = l) A.layers none

theorem moduleLayerOf_eq_iff (A : Architecture) (m : Id) (o : Option Id) :
    moduleLayerOf A m = o ↔ ModuleLayerLookup A m o := by
  unfold moduleLayerOf ModuleLayerLookup
  cases o with
  | none =>
      rw [Option.map_eq_none_iff, find?_eq_none_iff_firstMatch]
      simp [FirstMatch, beq_iff_eq]
  | some l =>
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨ml, hfind, rfl⟩
        have hfw := (find?_eq_some_iff_firstWhere
          (p := fun x : ModuleLayer => x.module_ == m)
          (l := A.moduleLayers) (a := ml)).1 hfind
        exact ⟨ml, by simpa [beq_iff_eq] using hfw, rfl⟩
      · rintro ⟨ml, hfw, rfl⟩
        refine ⟨ml, ?_, rfl⟩
        exact (find?_eq_some_iff_firstWhere
          (p := fun x : ModuleLayer => x.module_ == m)
          (l := A.moduleLayers) (a := ml)).2
          (by simpa [beq_iff_eq] using hfw)

theorem layerRankOf_eq_iff (A : Architecture) (l : Id) (o : Option Nat) :
    layerRankOf A l = o ↔ LayerRankLookup A l o := by
  unfold layerRankOf LayerRankLookup
  cases o with
  | none =>
      rw [Option.map_eq_none_iff, find?_eq_none_iff_firstMatch]
      simp [FirstMatch, beq_iff_eq]
  | some r =>
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨layer, hfind, rfl⟩
        have hfw := (find?_eq_some_iff_firstWhere
          (p := fun x : Layer => x.id == l)
          (l := A.layers) (a := layer)).1 hfind
        exact ⟨layer, by simpa [beq_iff_eq] using hfw, rfl⟩
      · rintro ⟨layer, hfw, rfl⟩
        refine ⟨layer, ?_, rfl⟩
        exact (find?_eq_some_iff_firstWhere
          (p := fun x : Layer => x.id == l)
          (l := A.layers) (a := layer)).2
          (by simpa [beq_iff_eq] using hfw)

def DependencyLayerViolationSpec (A : Architecture) (d : ModuleDependency) : Prop :=
  ∃ sourceLayer targetLayer sourceRank targetRank,
    ModuleLayerLookup A d.source (some sourceLayer) ∧
      ModuleLayerLookup A d.target (some targetLayer) ∧
        LayerRankLookup A sourceLayer (some sourceRank) ∧
          LayerRankLookup A targetLayer (some targetRank) ∧
            targetRank > sourceRank

theorem dependencyLayerViolation_eq_true_iff (A : Architecture)
    (d : ModuleDependency) :
    dependencyLayerViolation A d = true ↔ DependencyLayerViolationSpec A d := by
  have hfun : dependencyLayerViolation A d = true ↔
      ∃ sl tl sr tr,
        moduleLayerOf A d.source = some sl ∧
          moduleLayerOf A d.target = some tl ∧
            layerRankOf A sl = some sr ∧
              layerRankOf A tl = some tr ∧ tr > sr := by
    unfold dependencyLayerViolation
    cases h1 : moduleLayerOf A d.source with
    | none => simp [h1]
    | some sl =>
        cases h2 : moduleLayerOf A d.target with
        | none => simp [h1, h2]
        | some tl =>
            cases h3 : layerRankOf A sl with
            | none => simp [h1, h2, h3]
            | some sr =>
                cases h4 : layerRankOf A tl with
                | none => simp [h1, h2, h3, h4]
                | some tr => simp [h1, h2, h3, h4]
  rw [hfun]
  unfold DependencyLayerViolationSpec
  constructor
  · rintro ⟨sl, tl, sr, tr, hsrc, htgt, hsr, htr, hgt⟩
    refine ⟨sl, tl, sr, tr, ?_, ?_, ?_, ?_, hgt⟩
    · exact (moduleLayerOf_eq_iff A d.source (some sl)).1 hsrc
    · exact (moduleLayerOf_eq_iff A d.target (some tl)).1 htgt
    · exact (layerRankOf_eq_iff A sl (some sr)).1 hsr
    · exact (layerRankOf_eq_iff A tl (some tr)).1 htr
  · rintro ⟨sl, tl, sr, tr, hsrc, htgt, hsr, htr, hgt⟩
    refine ⟨sl, tl, sr, tr, ?_, ?_, ?_, ?_, hgt⟩
    · exact (moduleLayerOf_eq_iff A d.source (some sl)).2 hsrc
    · exact (moduleLayerOf_eq_iff A d.target (some tl)).2 htgt
    · exact (layerRankOf_eq_iff A sl (some sr)).2 hsr
    · exact (layerRankOf_eq_iff A tl (some tr)).2 htr

theorem mem_layerViolations_iff (A : Architecture) (d : ModuleDependency) :
    d ∈ layerViolations A ↔
      d ∈ A.moduleDependencies ∧ DependencyLayerViolationSpec A d := by
  unfold layerViolations
  rw [List.mem_filter]
  simp only [dependencyLayerViolation_eq_true_iff]

end Architecture

namespace Architecture

def ModuleEdge (A : Architecture) (u v : Id) : Prop :=
  ∃ d ∈ A.moduleDependencies, d.source = u ∧ d.target = v

theorem mem_expandModules_iff (A : Architecture) (frontier : List Id) (v : Id) :
    v ∈ expandModules A frontier ↔ ∃ u ∈ frontier, ModuleEdge A u v := by
  unfold expandModules ModuleEdge
  rw [List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨u, hu, hv⟩
    rw [List.mem_map] at hv
    rcases hv with ⟨d, hd, rfl⟩
    rw [List.mem_filter] at hd
    simp only [beq_iff_eq] at hd
    exact ⟨u, hu, d, hd.1, hd.2, rfl⟩
  · rintro ⟨u, hu, d, hd, hsrc, rfl⟩
    refine ⟨u, hu, ?_⟩
    rw [List.mem_map]
    refine ⟨d, ?_, rfl⟩
    rw [List.mem_filter]
    simp [hd, hsrc]

/-- A directed walk of `k` dependency steps from `u` to `v`. -/
inductive ReachesIn (A : Architecture) : Nat → Id → Id → Prop
  | zero {u : Id} : ReachesIn A 0 u u
  | succ {k : Nat} {u v w : Id} :
      ModuleEdge A u v → ReachesIn A k v w → ReachesIn A (k+1) u w

theorem reachesIn_zero_iff {A : Architecture} {u v : Id} :
    ReachesIn A 0 u v ↔ u = v := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst h
    exact ReachesIn.zero

theorem reachesIn_succ_iff {A : Architecture} {k : Nat} {u v : Id} :
    ReachesIn A (k+1) u v ↔
      ∃ w, ModuleEdge A u w ∧ ReachesIn A k w v := by
  constructor
  · intro h
    cases h with
    | succ hedge hpath => exact ⟨_, hedge, hpath⟩
  · rintro ⟨w, hedge, hpath⟩
    exact ReachesIn.succ hedge hpath

theorem mem_reachableWithin_iff (A : Architecture) (n : Nat)
    (frontier : List Id) (x : Id) :
    x ∈ reachableWithin A n frontier ↔
      ∃ f ∈ frontier, ∃ k, k ≤ n ∧ ReachesIn A k f x := by
  induction n generalizing frontier with
  | zero =>
      rw [reachableWithin]
      rw [List.mem_eraseDups]
      constructor
      · intro hx
        exact ⟨x, hx, 0, Nat.le_refl 0, ReachesIn.zero⟩
      · rintro ⟨f, hf, k, hk, hpath⟩
        have hk0 : k = 0 := Nat.le_zero.mp hk
        subst hk0
        rw [reachesIn_zero_iff] at hpath
        subst hpath
        exact hf
  | succ n ih =>
      rw [reachableWithin]
      rw [List.mem_eraseDups, List.mem_append]
      constructor
      · rintro (hx | hx)
        · rw [List.mem_eraseDups] at hx
          exact ⟨x, hx, 0, Nat.zero_le (n+1), ReachesIn.zero⟩
        · rw [ih] at hx
          rcases hx with ⟨f', hf', k, hk, hpath⟩
          rw [mem_expandModules_iff] at hf'
          rcases hf' with ⟨f, hf, hedge⟩
          refine ⟨f, hf, k+1, Nat.succ_le_succ hk, ?_⟩
          exact ReachesIn.succ hedge hpath
      · rintro ⟨f, hf, k, hk, hpath⟩
        cases k with
        | zero =>
            rw [reachesIn_zero_iff] at hpath
            subst hpath
            exact Or.inl (by rwa [List.mem_eraseDups])
        | succ k' =>
            rw [reachesIn_succ_iff] at hpath
            rcases hpath with ⟨v, hedge, hrest⟩
            have hk' : k' ≤ n := Nat.le_of_succ_le_succ hk
            refine Or.inr ?_
            rw [ih]
            refine ⟨v, ?_, k', hk', hrest⟩
            rw [mem_expandModules_iff]
            exact ⟨f, hf, hedge⟩

end Architecture

namespace Architecture

/-- There is a dependency walk returning to `m` in at most the check's
bounded number of steps. -/
def HasDependencyCycleFromSpec (A : Architecture) (m : Id) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ A.modules.length + 2 ∧ ReachesIn A k m m

theorem hasDependencyCycleFrom_eq_true_iff (A : Architecture) (m : Id) :
    hasDependencyCycleFrom A m = true ↔ HasDependencyCycleFromSpec A m := by
  unfold hasDependencyCycleFrom HasDependencyCycleFromSpec
  rw [List.contains_iff_mem, mem_reachableWithin_iff]
  constructor
  · rintro ⟨f, hf, k, hk, hpath⟩
    rcases (mem_expandModules_iff A [m] f).1 hf with ⟨u, hu, hedge⟩
    simp only [List.mem_singleton] at hu
    subst hu
    refine ⟨k+1, by omega, by omega, ?_⟩
    exact ReachesIn.succ hedge hpath
  · rintro ⟨k, hk1, hkmax, hpath⟩
    cases k with
    | zero => omega
    | succ k' =>
        rw [reachesIn_succ_iff] at hpath
        rcases hpath with ⟨v, hedge, hrest⟩
        have hk' : k' ≤ A.modules.length + 1 := by omega
        refine ⟨v, ?_, k', hk', hrest⟩
        rw [mem_expandModules_iff]
        exact ⟨m, by simp, hedge⟩

end Architecture

namespace Architecture

theorem length_eraseDups_le_aux {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : Nat) (l : List α), l.length = n → l.eraseDups.length ≤ l.length := by
  intro n
  refine Nat.strongRecOn n (fun n ih l hl => ?_)
  cases l with
  | nil => simp
  | cons a t =>
      rw [List.eraseDups_cons]
      have hlenFilter : (List.filter (fun b => !b == a) t).length ≤ t.length :=
        List.length_filter_le _ _
      have hlt : (List.filter (fun b => !b == a) t).length < n := by
        simp at hl
        omega
      have ih' := ih (List.filter (fun b => !b == a) t).length hlt
        (List.filter (fun b => !b == a) t) rfl
      simp only [List.length_cons]
      omega

theorem length_eraseDups_le {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.length ≤ l.length :=
  length_eraseDups_le_aux l.length l rfl

theorem nodup_length_le_of_forall_mem {α : Type} [BEq α] [LawfulBEq α]
    {xs L : List α} (hnod : xs.Nodup)
    (hsub : ∀ x, x ∈ xs → x ∈ L) : xs.length ≤ L.length := by
  classical
  let p : α → Bool := fun x => decide (x ∈ xs)
  let L' := L.eraseDups.filter p
  have hL'nod : L'.Nodup := by
    exact List.Sublist.nodup (List.filter_sublist (p := p) (l := L.eraseDups))
      (ListSpec.nodup_eraseDups L)
  have hmem : ∀ x, x ∈ xs ↔ x ∈ L' := by
    intro x
    constructor
    · intro hx
      rw [List.mem_filter, List.mem_eraseDups]
      exact ⟨hsub x hx, by simp [p, hx]⟩
    · intro hx
      rw [List.mem_filter] at hx
      have hdec : p x = true := hx.2
      simpa [p] using hdec
  have hlenEq := ListSpec.nodup_length_eq_of_mem_iff hnod hL'nod hmem
  rw [hlenEq]
  have hfilterLe : L'.length ≤ (L.eraseDups).length :=
    List.Sublist.length_le (List.filter_sublist (p := p) (l := L.eraseDups))
  have heraseLe : (L.eraseDups).length ≤ L.length := length_eraseDups_le L
  omega

inductive Walk (A : Architecture) : Id → List Id → Id → Prop
  | here (u : Id) : Walk A u [] u
  | step {u v w : Id} {rest : List Id} :
      ModuleEdge A u v → Walk A v rest w → Walk A u (v :: rest) w

theorem Walk.toReachesIn {A : Architecture} {u v : Id} {nodes : List Id}
    (h : Walk A u nodes v) : ReachesIn A nodes.length u v := by
  induction h with
  | here u => exact ReachesIn.zero
  | step edge hrest ih => exact ReachesIn.succ edge ih

theorem ReachesIn.toWalk {A : Architecture} {u v : Id} {k : Nat}
    (h : ReachesIn A k u v) :
    ∃ nodes, nodes.length = k ∧ Walk A u nodes v := by
  induction h with
  | zero => exact ⟨[], rfl, Walk.here _⟩
  | succ edge hrest ih =>
      rcases ih with ⟨nodes, hlen, hwalk⟩
      exact ⟨_, by simp [hlen], Walk.step edge hwalk⟩

end Architecture

namespace Architecture

theorem Walk.append {A : Architecture} :
    ∀ {u v w : Id} {xs ys : List Id},
      Walk A u xs v → Walk A v ys w → Walk A u (xs ++ ys) w := by
  intro u v w xs ys h1 h2
  induction h1 generalizing ys w with
  | here => simpa using h2
  | step edge hrest ih =>
      exact Walk.step edge (ih h2)

theorem Walk.split_at {A : Architecture} {u w x : Id} {pre post : List Id}
    (h : Walk A u (pre ++ x :: post) w) :
    ∃ hpre : Walk A u (pre ++ [x]) x, Walk A x post w := by
  induction pre generalizing u with
  | nil =>
      cases h with
      | step edge hrest =>
          exact ⟨Walk.step edge (Walk.here x), hrest⟩
  | cons y pre' ih =>
      cases h with
      | step edge hrest =>
          rcases ih hrest with ⟨hpre, hpost⟩
          exact ⟨Walk.step edge hpre, hpost⟩

end Architecture

namespace Architecture

theorem Walk.exists_shorter_of_not_nodup {A : Architecture} :
    ∀ {u v : Id} {nodes : List Id}, Walk A u nodes v → ¬ nodes.Nodup →
      ∃ nodes', Walk A u nodes' v ∧ nodes' ≠ [] ∧ nodes'.length < nodes.length
  | _, _, _, .here _, hnot => absurd List.nodup_nil hnot
  | u, v, _, .step (v := x) (rest := rest) edge hrest, hnot => by
      by_cases hrestNod : rest.Nodup
      · have hxmem : x ∈ rest := by
          by_cases hx : x ∈ rest
          · exact hx
          · exfalso
            exact hnot (List.nodup_cons.mpr ⟨hx, hrestNod⟩)
        rcases List.mem_iff_append.mp hxmem with ⟨pre, post, hsplit⟩
        rw [hsplit] at hrest
        obtain ⟨_, hpost⟩ := Walk.split_at hrest
        refine ⟨x :: post, Walk.step edge hpost, by simp, ?_⟩
        rw [hsplit]
        simp only [List.length_cons, List.length_append]
        omega
      · rcases Walk.exists_shorter_of_not_nodup hrest hrestNod with
          ⟨nodes', hwalk', hlt'⟩
        refine ⟨x :: nodes', Walk.step edge hwalk', by simp, ?_⟩
        simp only [List.length_cons]
        omega

end Architecture

namespace Architecture

theorem Walk.exists_nodup_of_nonempty (A : Architecture) :
    ∀ (n : Nat) (u v : Id) (nodes : List Id), nodes.length = n →
      Walk A u nodes v → nodes ≠ [] →
      ∃ nodes', Walk A u nodes' v ∧ nodes'.Nodup ∧ nodes' ≠ [] ∧
        nodes'.length ≤ nodes.length := by
  intro n
  refine Nat.strongRecOn n (fun n ih u v nodes hlen hwalk hne => ?_)
  by_cases hnod : nodes.Nodup
  · exact ⟨nodes, hwalk, hnod, hne, Nat.le_refl _⟩
  · rcases Walk.exists_shorter_of_not_nodup hwalk hnod with
      ⟨nodes', hwalk', hne', hlt'⟩
    have hlen' : nodes'.length < n := by omega
    rcases ih nodes'.length hlen' u v nodes' rfl hwalk' hne' with
      ⟨nodes'', hwalk'', hnod'', hne'', hle''⟩
    exact ⟨nodes'', hwalk'', hnod'', hne'', Nat.le_trans hle'' (Nat.le_of_lt hlt')⟩

theorem Walk.nodes_mem_of_declared {A : Architecture}
    (hdeps : ∀ d ∈ A.moduleDependencies,
      d.source ∈ A.modules.map Module.id ∧
        d.target ∈ A.modules.map Module.id) :
    ∀ {u v : Id} {nodes : List Id}, Walk A u nodes v →
      u ∈ A.modules.map Module.id →
        ∀ x ∈ nodes, x ∈ A.modules.map Module.id
  | _, _, _, .here _, _, _, hx => by simp at hx
  | _, _, _, .step (v := x) (rest := rest) edge hrest, hu, y, hy => by
      have hxDecl : x ∈ A.modules.map Module.id := by
        unfold ModuleEdge at edge
        rcases edge with ⟨d, hd, hsrc, htgt⟩
        have hdT := (hdeps d hd).2
        rwa [htgt] at hdT
      rcases List.mem_cons.mp hy with rfl | hyrest
      · exact hxDecl
      · exact Walk.nodes_mem_of_declared hdeps hrest hxDecl y hyrest

end Architecture

namespace Architecture

/-- A positive-length dependency walk from `m` back to `m`. -/
def HasDependencyCycleSpec (A : Architecture) (m : Id) : Prop :=
  ∃ k, 1 ≤ k ∧ ReachesIn A k m m

theorem hasDependencyCycleFrom_iff_cycle (A : Architecture) (m : Id)
    (hdeps : ∀ d ∈ A.moduleDependencies,
      d.source ∈ A.modules.map Module.id ∧
        d.target ∈ A.modules.map Module.id)
    (hm : m ∈ A.modules.map Module.id) :
    hasDependencyCycleFrom A m = true ↔ HasDependencyCycleSpec A m := by
  rw [hasDependencyCycleFrom_eq_true_iff]
  constructor
  · rintro ⟨k, hk1, _, hpath⟩
    exact ⟨k, hk1, hpath⟩
  · rintro ⟨k, hk1, hpath⟩
    rcases ReachesIn.toWalk hpath with ⟨nodes, hlen, hwalk⟩
    have hnodesNonempty : nodes ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      simp at hlen
      omega
    rcases Walk.exists_nodup_of_nonempty A nodes.length m m nodes rfl hwalk hnodesNonempty with
      ⟨nodes', hwalk', hnod', hne', hle⟩
    have hsub : ∀ x, x ∈ nodes' → x ∈ A.modules.map Module.id :=
      Walk.nodes_mem_of_declared hdeps hwalk' hm
    have hlenNod : nodes'.length ≤ (A.modules.map Module.id).length :=
      nodup_length_le_of_forall_mem hnod' hsub
    have hmapLen : (A.modules.map Module.id).length = A.modules.length :=
      List.length_map _
    have hk1' : 1 ≤ nodes'.length := by
      cases nodes' with
      | nil => exact absurd rfl hne'
      | cons _ _ => simp
    have hkBound : nodes'.length ≤ A.modules.length + 2 := by omega
    refine ⟨nodes'.length, hk1', hkBound, ?_⟩
    exact Walk.toReachesIn hwalk'

end Architecture

namespace Architecture

def CyclicModuleSpec (A : Architecture) (m : Id) : Prop :=
  m ∈ A.modules.map Module.id ∧ HasDependencyCycleFromSpec A m

theorem mem_cyclicModules_iff (A : Architecture) (m : Id) :
    m ∈ cyclicModules A ↔ CyclicModuleSpec A m := by
  unfold cyclicModules CyclicModuleSpec
  rw [List.mem_filter]
  simp only [hasDependencyCycleFrom_eq_true_iff]

def LayerOrderOkSpec (A : Architecture) : Prop :=
  ∀ d, d ∈ A.moduleDependencies → ¬ DependencyLayerViolationSpec A d

def ModulePolicyOkSpec (A : Architecture) : Prop :=
  LayerOrderOkSpec A ∧ ∀ m, ¬ CyclicModuleSpec A m

theorem layerViolations_eq_nil_iff (A : Architecture) :
    layerViolations A = [] ↔ LayerOrderOkSpec A := by
  constructor
  · intro h d hd hviol
    have hmem := (mem_layerViolations_iff A d).2 ⟨hd, hviol⟩
    rw [h] at hmem
    simp at hmem
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro d hmem
    rcases (mem_layerViolations_iff A d).1 hmem with ⟨hd, hviol⟩
    exact h d hd hviol

theorem cyclicModules_eq_nil_iff (A : Architecture) :
    cyclicModules A = [] ↔ ∀ m, ¬ CyclicModuleSpec A m := by
  constructor
  · intro h m hcyc
    have hmem := (mem_cyclicModules_iff A m).2 hcyc
    rw [h] at hmem
    simp at hmem
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro m hmem
    exact h m ((mem_cyclicModules_iff A m).1 hmem)

theorem modulePolicyOk_eq_true_iff (A : Architecture) :
    modulePolicyOk A = true ↔ ModulePolicyOkSpec A := by
  unfold modulePolicyOk ModulePolicyOkSpec
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [layerViolations_eq_nil_iff, cyclicModules_eq_nil_iff]

end Architecture

namespace Architecture

/-- Every dependency endpoint is a declared module. -/
def ModuleDependenciesDeclared (A : Architecture) : Prop :=
  ∀ d ∈ A.moduleDependencies,
    d.source ∈ A.modules.map Module.id ∧
      d.target ∈ A.modules.map Module.id

theorem mem_cyclicModules_iff_cycle (A : Architecture) (m : Id)
    (hdeps : ModuleDependenciesDeclared A)
    (hm : m ∈ A.modules.map Module.id) :
    m ∈ cyclicModules A ↔ HasDependencyCycleSpec A m := by
  rw [mem_cyclicModules_iff]
  constructor
  · rintro ⟨_, hbounded⟩
    have htrue := (hasDependencyCycleFrom_eq_true_iff A m).2 hbounded
    exact (hasDependencyCycleFrom_iff_cycle A m hdeps hm).1 htrue
  · intro hcyc
    refine ⟨hm, ?_⟩
    have htrue := (hasDependencyCycleFrom_iff_cycle A m hdeps hm).2 hcyc
    exact (hasDependencyCycleFrom_eq_true_iff A m).1 htrue

theorem modulePolicyOk_eq_true_iff_of_declared (A : Architecture)
    (hdeps : ModuleDependenciesDeclared A) :
    modulePolicyOk A = true ↔
      (∀ d, d ∈ A.moduleDependencies → ¬ DependencyLayerViolationSpec A d) ∧
        (∀ m, m ∈ A.modules.map Module.id → ¬ HasDependencyCycleSpec A m) := by
  rw [modulePolicyOk_eq_true_iff]
  unfold ModulePolicyOkSpec CyclicModuleSpec LayerOrderOkSpec
  constructor
  · rintro ⟨hlayer, hcyc⟩
    refine ⟨hlayer, ?_⟩
    intro m hm hcycle
    have hmem := (hasDependencyCycleFrom_iff_cycle A m hdeps hm).2 hcycle
    exact hcyc m ⟨hm, (hasDependencyCycleFrom_eq_true_iff A m).1 hmem⟩
  · rintro ⟨hlayer, hcyc⟩
    refine ⟨hlayer, ?_⟩
    intro m hm
    rcases hm with ⟨hmDecl, hbounded⟩
    have htrue := (hasDependencyCycleFrom_eq_true_iff A m).2 hbounded
    exact hcyc m hmDecl ((hasDependencyCycleFrom_iff_cycle A m hdeps hmDecl).1 htrue)

end Architecture
