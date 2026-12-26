import Architecture.Semantics.InformationFlow
import Architecture.Specs.Security
import Architecture.Specs.Modules

namespace Architecture

theorem connectorClientComponent_eq_iff (A : Architecture) (k : Connector)
    (o : Option Id) :
    connectorClientComponent A k = o ↔ ConnectorClientSpec A k o := by
  unfold connectorClientComponent ConnectorClientSpec
  exact portOwnerComponent_eq_iff A k.client o

theorem connectorServerComponent_eq_iff (A : Architecture) (k : Connector)
    (o : Option Id) :
    connectorServerComponent A k = o ↔ ConnectorServerSpec A k o := by
  unfold connectorServerComponent ConnectorServerSpec
  exact portOwnerComponent_eq_iff A k.server o

/-- Independent specification of `declassifierBlocksRank`: a declared
declassifier on the connector, with a declared principal approver, unexpired,
covering source rank `srcRank`, and targeting a strictly lower rank. -/
def DeclassifierBlocksSpec (A : Architecture) (connector : Id) (srcRank : Nat) : Prop :=
  ∃ d ∈ A.declassifiers,
    d.connector = connector ∧
      (∃ p ∈ A.principals, p.id = d.approver) ∧
      A.asOf ≤ d.expiresAt ∧
      srcRank ≤ d.maxSourceClassification.rank ∧
      d.targetClassification.rank < srcRank

theorem declassifierBlocksRank_eq_true_iff (A : Architecture) (connector : Id)
    (srcRank : Nat) :
    declassifierBlocksRank A connector srcRank = true ↔
      DeclassifierBlocksSpec A connector srcRank := by
  unfold declassifierBlocksRank DeclassifierBlocksSpec
  rw [List.any_eq_true]
  constructor
  · rintro ⟨d, hd, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hcond
    rcases hcond with ⟨⟨⟨⟨hconn, hprin⟩, hexp⟩, hsrc⟩, htgt⟩
    rcases hprin with ⟨p, hp, hpid⟩
    exact ⟨d, hd, hconn, ⟨p, hp, by simpa using hpid⟩,
      by simpa using hexp, by simpa using hsrc, by simpa using htgt⟩
  · rintro ⟨d, hd, hconn, ⟨p, hp, hpid⟩, hexp, hsrc, htgt⟩
    refine ⟨d, hd, ?_⟩
    have hprin : (A.principals.any (fun p => p.id == d.approver)) = true := by
      rw [List.any_eq_true]
      exact ⟨p, hp, by simp [hpid]⟩
    simp [hconn, hprin, hexp, hsrc, htgt]

/-- Independent specification of one unblocked flow step along a connector:
client to server, or server back to client for synchronous connectors,
provided no valid declassifier blocks the connector at `srcRank`. -/
def FlowEdgeSpec (A : Architecture) (srcRank : Nat) (u v : Id) : Prop :=
  ∃ k ∈ A.connectors,
    ¬ DeclassifierBlocksSpec A k.id srcRank ∧
      ((ConnectorClientSpec A k (some u) ∧ ConnectorServerSpec A k (some v)) ∨
        (k.mode = .sync ∧ ConnectorClientSpec A k (some v) ∧
          ConnectorServerSpec A k (some u)))

theorem connectorFlowStep_eq_true_iff (A : Architecture) (srcRank : Nat)
    (k : Connector) (u v : Id) :
    connectorFlowStep A srcRank k u v = true ↔
      ¬ DeclassifierBlocksSpec A k.id srcRank ∧
        ((ConnectorClientSpec A k (some u) ∧ ConnectorServerSpec A k (some v)) ∨
          (k.mode = .sync ∧ ConnectorClientSpec A k (some v) ∧
            ConnectorServerSpec A k (some u))) := by
  cases hc : connectorClientComponent A k with
  | none =>
      constructor
      · intro h
        unfold connectorFlowStep at h
        rw [hc] at h
        simp at h
      · rintro ⟨_, (⟨hcl, _⟩ | ⟨_, hcl, _⟩)⟩
        · have heq := (connectorClientComponent_eq_iff A k (some u)).2 hcl
          rw [hc] at heq
          simp at heq
        · have heq := (connectorClientComponent_eq_iff A k (some v)).2 hcl
          rw [hc] at heq
          simp at heq
  | some c =>
      cases hs : connectorServerComponent A k with
      | none =>
          constructor
          · intro h
            unfold connectorFlowStep at h
            rw [hc, hs] at h
            simp at h
          · rintro ⟨_, (⟨_, hsv⟩ | ⟨_, _, hsv⟩)⟩
            · have heq := (connectorServerComponent_eq_iff A k (some v)).2 hsv
              rw [hs] at heq
              simp at heq
            · have heq := (connectorServerComponent_eq_iff A k (some u)).2 hsv
              rw [hs] at heq
              simp at heq
      | some s =>
          have hclspec : ConnectorClientSpec A k (some c) :=
            (connectorClientComponent_eq_iff A k (some c)).1 hc
          have hsrvspec : ConnectorServerSpec A k (some s) :=
            (connectorServerComponent_eq_iff A k (some s)).1 hs
          cases hbb : declassifierBlocksRank A k.id srcRank with
          | true =>
              have hbSpec : DeclassifierBlocksSpec A k.id srcRank :=
                (declassifierBlocksRank_eq_true_iff A k.id srcRank).1 hbb
              constructor
              · intro h
                unfold connectorFlowStep at h
                rw [hc, hs, hbb] at h
                simp at h
              · rintro ⟨hnot, _⟩
                exact absurd hbSpec hnot
          | false =>
              have hnotSpec : ¬ DeclassifierBlocksSpec A k.id srcRank := by
                intro hb
                have htrue := (declassifierBlocksRank_eq_true_iff A k.id srcRank).2 hb
                rw [hbb] at htrue
                simp at htrue
              constructor
              · intro h
                unfold connectorFlowStep at h
                rw [hc, hs, hbb] at h
                simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true,
                  Bool.and_eq_true, beq_iff_eq] at h
                rcases h with ⟨hu, hv⟩ | ⟨⟨hmode, hu⟩, hv⟩
                · refine ⟨hnotSpec, Or.inl ⟨?_, ?_⟩⟩
                  · rw [hu]
                    exact hclspec
                  · rw [hv]
                    exact hsrvspec
                · refine ⟨hnotSpec, Or.inr ⟨?_, ?_, ?_⟩⟩
                  · exact hmode
                  · rw [hv]
                    exact hclspec
                  · rw [hu]
                    exact hsrvspec
              · rintro ⟨_, (⟨hcl, hsv⟩ | ⟨hmode, hcl, hsv⟩)⟩
                · have hu : u = c := by
                    have h1 : PortOwnerComponentSpec A k.client (some u) := hcl
                    have h2 : PortOwnerComponentSpec A k.client (some c) := hclspec
                    exact portOwnerSomeUnique h1 h2
                  have hv : v = s := by
                    have h1 : PortOwnerComponentSpec A k.server (some v) := hsv
                    have h2 : PortOwnerComponentSpec A k.server (some s) := hsrvspec
                    exact portOwnerSomeUnique h1 h2
                  unfold connectorFlowStep
                  rw [hc, hs, hbb]
                  simp [hu, hv]
                · have hv : v = c := by
                    have h1 : PortOwnerComponentSpec A k.client (some v) := hcl
                    have h2 : PortOwnerComponentSpec A k.client (some c) := hclspec
                    exact portOwnerSomeUnique h1 h2
                  have hu : u = s := by
                    have h1 : PortOwnerComponentSpec A k.server (some u) := hsv
                    have h2 : PortOwnerComponentSpec A k.server (some s) := hsrvspec
                    exact portOwnerSomeUnique h1 h2
                  unfold connectorFlowStep
                  rw [hc, hs, hbb]
                  simp [hu, hv, hmode]

theorem mem_expandFlow_iff (A : Architecture) (srcRank : Nat) (frontier : List Id)
    (v : Id) :
    v ∈ expandFlow A srcRank frontier ↔
      ∃ u ∈ frontier, FlowEdgeSpec A srcRank u v := by
  constructor
  · intro hv
    unfold expandFlow at hv
    rw [List.mem_eraseDups, List.mem_flatMap] at hv
    rcases hv with ⟨u, hu, hv⟩
    rw [List.mem_flatMap] at hv
    rcases hv with ⟨k, hk, hkv⟩
    cases hc : connectorClientComponent A k with
    | none =>
        rw [hc] at hkv
        simp at hkv
    | some c =>
        cases hs : connectorServerComponent A k with
        | none =>
            rw [hc, hs] at hkv
            simp at hkv
        | some s =>
            rw [hc, hs] at hkv
            have hkv' : v ∈ (if connectorFlowStep A srcRank k u s then [s] else []) ++
                (if connectorFlowStep A srcRank k u c then [c] else []) := hkv
            rw [List.mem_append] at hkv'
            rcases hkv' with hmem | hmem
            · by_cases hstep : connectorFlowStep A srcRank k u s = true
              · simp [hstep] at hmem
                subst hmem
                exact ⟨u, hu, k, hk,
                  (connectorFlowStep_eq_true_iff A srcRank k u v).1 hstep⟩
              · simp [hstep] at hmem
            · by_cases hstep : connectorFlowStep A srcRank k u c = true
              · simp [hstep] at hmem
                subst hmem
                exact ⟨u, hu, k, hk,
                  (connectorFlowStep_eq_true_iff A srcRank k u v).1 hstep⟩
              · simp [hstep] at hmem
  · rintro ⟨u, hu, k, hk, hnot, hor⟩
    have hstep : connectorFlowStep A srcRank k u v = true :=
      (connectorFlowStep_eq_true_iff A srcRank k u v).2 ⟨hnot, hor⟩
    unfold expandFlow
    rw [List.mem_eraseDups, List.mem_flatMap]
    refine ⟨u, hu, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨k, hk, ?_⟩
    rcases hor with ⟨hcl, hsv⟩ | ⟨_, hcl, hsv⟩
    · have hcEq : connectorClientComponent A k = some u :=
        (connectorClientComponent_eq_iff A k (some u)).2 hcl
      have hsEq : connectorServerComponent A k = some v :=
        (connectorServerComponent_eq_iff A k (some v)).2 hsv
      rw [hcEq, hsEq]
      show v ∈ (if connectorFlowStep A srcRank k u v then [v] else []) ++
        (if connectorFlowStep A srcRank k u u then [u] else [])
      apply List.mem_append_left
      simp [hstep]
    · have hcEq : connectorClientComponent A k = some v :=
        (connectorClientComponent_eq_iff A k (some v)).2 hcl
      have hsEq : connectorServerComponent A k = some u :=
        (connectorServerComponent_eq_iff A k (some u)).2 hsv
      rw [hcEq, hsEq]
      show v ∈ (if connectorFlowStep A srcRank k u u then [u] else []) ++
        (if connectorFlowStep A srcRank k u v then [v] else [])
      apply List.mem_append_right
      simp [hstep]

/-- A directed walk of `k` unblocked flow steps from `u` to `v` at source
rank `srcRank`. -/
inductive FlowReachesIn (A : Architecture) (srcRank : Nat) : Nat → Id → Id → Prop
  | zero {u : Id} : FlowReachesIn A srcRank 0 u u
  | succ {k : Nat} {u v w : Id} :
      FlowEdgeSpec A srcRank u v → FlowReachesIn A srcRank k v w →
        FlowReachesIn A srcRank (k + 1) u w

theorem flowReachesIn_zero_iff {A : Architecture} {srcRank : Nat} {u v : Id} :
    FlowReachesIn A srcRank 0 u v ↔ u = v := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst h
    exact FlowReachesIn.zero

theorem flowReachesIn_succ_iff {A : Architecture} {srcRank : Nat} {k : Nat}
    {u v : Id} :
    FlowReachesIn A srcRank (k + 1) u v ↔
      ∃ w, FlowEdgeSpec A srcRank u w ∧ FlowReachesIn A srcRank k w v := by
  constructor
  · intro h
    cases h with
    | succ hedge hpath => exact ⟨_, hedge, hpath⟩
  · rintro ⟨w, hedge, hpath⟩
    exact FlowReachesIn.succ hedge hpath

theorem mem_flowReachableWithin_iff (A : Architecture) (srcRank : Nat) (n : Nat)
    (frontier : List Id) (x : Id) :
    x ∈ flowReachableWithin A srcRank n frontier ↔
      ∃ f ∈ frontier, ∃ k, k ≤ n ∧ FlowReachesIn A srcRank k f x := by
  induction n generalizing frontier with
  | zero =>
      rw [flowReachableWithin]
      rw [List.mem_eraseDups]
      constructor
      · intro hx
        exact ⟨x, hx, 0, Nat.le_refl 0, FlowReachesIn.zero⟩
      · rintro ⟨f, hf, k, hk, hpath⟩
        have hk0 : k = 0 := Nat.le_zero.mp hk
        subst hk0
        rw [flowReachesIn_zero_iff] at hpath
        subst hpath
        exact hf
  | succ n ih =>
      rw [flowReachableWithin]
      rw [List.mem_eraseDups, List.mem_append]
      constructor
      · rintro (hx | hx)
        · rw [List.mem_eraseDups] at hx
          exact ⟨x, hx, 0, Nat.zero_le (n + 1), FlowReachesIn.zero⟩
        · rw [ih] at hx
          rcases hx with ⟨f', hf', k, hk, hpath⟩
          rw [mem_expandFlow_iff] at hf'
          rcases hf' with ⟨f, hf, hedge⟩
          refine ⟨f, hf, k + 1, Nat.succ_le_succ hk, ?_⟩
          exact FlowReachesIn.succ hedge hpath
      · rintro ⟨f, hf, k, hk, hpath⟩
        cases k with
        | zero =>
            rw [flowReachesIn_zero_iff] at hpath
            subst hpath
            exact Or.inl (by rwa [List.mem_eraseDups])
        | succ k' =>
            rw [flowReachesIn_succ_iff] at hpath
            rcases hpath with ⟨v, hedge, hrest⟩
            have hk' : k' ≤ n := Nat.le_of_succ_le_succ hk
            refine Or.inr ?_
            rw [ih]
            refine ⟨v, ?_, k', hk', hrest⟩
            rw [mem_expandFlow_iff]
            exact ⟨f, hf, hedge⟩

theorem mem_storeReaders_iff (A : Architecture) (store u : Id) :
    u ∈ storeReaders A store ↔
      ∃ r ∈ A.reads, r.store = store ∧ r.reader = u := by
  unfold storeReaders
  rw [List.mem_map]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [List.mem_filter] at hr
    simp only [beq_iff_eq] at hr
    exact ⟨r, hr.1, hr.2, rfl⟩
  · rintro ⟨r, hr, hstore, rfl⟩
    refine ⟨r, ?_, rfl⟩
    rw [List.mem_filter]
    simp [hr, hstore]

theorem mem_transitiveFlowViolationsForStore_iff (A : Architecture)
    (sc : StoreClassification) (w : TransitiveFlowViolation) :
    w ∈ transitiveFlowViolationsForStore A sc ↔
      w.store = sc.store ∧ w.storeClassification = sc.classification ∧
        ClearanceForSpec A w.sinkComponent (some w.sinkClearance) ∧
        w.sinkClearance.rank < sc.classification.rank ∧
        ∃ u ∈ storeReaders A sc.store, ∃ k, k ≤ A.components.length + 1 ∧
          FlowReachesIn A sc.classification.rank k u w.sinkComponent := by
  rcases w with ⟨wstore, wclassif, wsink, wclear⟩
  unfold transitiveFlowViolationsForStore
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨c, hcReached, hsome⟩
    rw [mem_flowReachableWithin_iff] at hcReached
    rcases hcReached with ⟨f, hf, k, hk, hreach⟩
    rw [List.mem_eraseDups] at hf
    cases hcl : clearanceFor A c with
    | none =>
        simp [hcl] at hsome
    | some cl =>
        by_cases hrank : cl.rank < sc.classification.rank
        · simp only [hcl, hrank, ↓reduceIte, Option.some.injEq] at hsome
          simp only [TransitiveFlowViolation.mk.injEq] at hsome
          rcases hsome with ⟨hstore, hclassif, hsink, hclearEq⟩
          subst hsink
          subst hclearEq
          have hclearSpec : ClearanceForSpec A c (some cl) :=
            (clearanceFor_eq_iff A c (some cl)).1 hcl
          exact ⟨hstore.symm, hclassif.symm, hclearSpec, hrank,
            f, hf, k, hk, hreach⟩
        · simp [hcl, hrank] at hsome
  · rintro ⟨hstore, hclassif, hclearSpec, hrank, u, hu, k, hk, hreach⟩
    have hclEq : clearanceFor A wsink = some wclear :=
      (clearanceFor_eq_iff A wsink (some wclear)).2 hclearSpec
    refine ⟨wsink, ?_, ?_⟩
    · rw [mem_flowReachableWithin_iff]
      exact ⟨u, List.mem_eraseDups.2 hu, k, hk, hreach⟩
    · simp only [hclEq, hrank, ↓reduceIte, Option.some.injEq]
      simp [hstore, hclassif]

theorem mem_transitiveFlowViolations_iff (A : Architecture)
    (w : TransitiveFlowViolation) :
    w ∈ transitiveFlowViolations A ↔
      ∃ sc ∈ A.dataClassifications,
        w.store = sc.store ∧ w.storeClassification = sc.classification ∧
          ClearanceForSpec A w.sinkComponent (some w.sinkClearance) ∧
          w.sinkClearance.rank < sc.classification.rank ∧
          ∃ u ∈ storeReaders A sc.store, ∃ k, k ≤ A.components.length + 1 ∧
            FlowReachesIn A sc.classification.rank k u w.sinkComponent := by
  unfold transitiveFlowViolations
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨sc, hsc, hw⟩
    rcases (mem_transitiveFlowViolationsForStore_iff A sc w).1 hw with
      ⟨hstore, hclassif, hclear, hrank, hwalk⟩
    exact ⟨sc, hsc, hstore, hclassif, hclear, hrank, hwalk⟩
  · rintro ⟨sc, hsc, hstore, hclassif, hclear, hrank, hwalk⟩
    refine ⟨sc, hsc, ?_⟩
    exact (mem_transitiveFlowViolationsForStore_iff A sc w).2
      ⟨hstore, hclassif, hclear, hrank, hwalk⟩

/-- Every connector endpoint component and every reader is a declared
component of `A`. -/
def FlowEndpointsDeclared (A : Architecture) : Prop :=
  (∀ k ∈ A.connectors, ∀ c, connectorClientComponent A k = some c →
    c ∈ A.components) ∧
  (∀ k ∈ A.connectors, ∀ c, connectorServerComponent A k = some c →
    c ∈ A.components) ∧
  (∀ r ∈ A.reads, r.reader ∈ A.components)

theorem flowEdgeSpec_endpoints_mem_components {A : Architecture} {srcRank : Nat}
    {u v : Id} (hdecl : FlowEndpointsDeclared A)
    (h : FlowEdgeSpec A srcRank u v) :
    u ∈ A.components ∧ v ∈ A.components := by
  rcases h with ⟨k, hk, _, hor⟩
  rcases hor with ⟨hcl, hsv⟩ | ⟨_, hcl, hsv⟩
  · constructor
    · exact hdecl.1 k hk u ((connectorClientComponent_eq_iff A k (some u)).2 hcl)
    · exact hdecl.2.1 k hk v ((connectorServerComponent_eq_iff A k (some v)).2 hsv)
  · constructor
    · exact hdecl.2.1 k hk u ((connectorServerComponent_eq_iff A k (some u)).2 hsv)
    · exact hdecl.1 k hk v ((connectorClientComponent_eq_iff A k (some v)).2 hcl)

/-- A flow walk, recording the intermediate components visited. -/
inductive FlowWalk (A : Architecture) (srcRank : Nat) : Id → List Id → Id → Prop
  | here (u : Id) : FlowWalk A srcRank u [] u
  | step {u v w : Id} {rest : List Id} :
      FlowEdgeSpec A srcRank u v → FlowWalk A srcRank v rest w →
        FlowWalk A srcRank u (v :: rest) w

theorem FlowWalk.toFlowReachesIn {A : Architecture} {srcRank : Nat}
    {u v : Id} {nodes : List Id}
    (h : FlowWalk A srcRank u nodes v) :
    FlowReachesIn A srcRank nodes.length u v := by
  induction h with
  | here u => exact FlowReachesIn.zero
  | step edge hrest ih => exact FlowReachesIn.succ edge ih

theorem FlowReachesIn.toFlowWalk {A : Architecture} {srcRank : Nat}
    {u v : Id} {k : Nat}
    (h : FlowReachesIn A srcRank k u v) :
    ∃ nodes, nodes.length = k ∧ FlowWalk A srcRank u nodes v := by
  induction h with
  | zero => exact ⟨[], rfl, FlowWalk.here _⟩
  | succ edge hrest ih =>
      rcases ih with ⟨nodes, hlen, hwalk⟩
      exact ⟨_, by simp [hlen], FlowWalk.step edge hwalk⟩

theorem FlowWalk.split_at {A : Architecture} {srcRank : Nat}
    {u w x : Id} {pre post : List Id}
    (h : FlowWalk A srcRank u (pre ++ x :: post) w) :
    ∃ _hpre : FlowWalk A srcRank u (pre ++ [x]) x,
      FlowWalk A srcRank x post w := by
  induction pre generalizing u with
  | nil =>
      cases h with
      | step edge hrest =>
          exact ⟨FlowWalk.step edge (FlowWalk.here x), hrest⟩
  | cons y pre' ih =>
      cases h with
      | step edge hrest =>
          rcases ih hrest with ⟨hpre, hpost⟩
          exact ⟨FlowWalk.step edge hpre, hpost⟩

theorem FlowWalk.exists_shorter_of_not_nodup {A : Architecture} {srcRank : Nat} :
    ∀ {u v : Id} {nodes : List Id}, FlowWalk A srcRank u nodes v →
      ¬ nodes.Nodup →
      ∃ nodes', FlowWalk A srcRank u nodes' v ∧ nodes' ≠ [] ∧
        nodes'.length < nodes.length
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
        obtain ⟨_, hpost⟩ := FlowWalk.split_at hrest
        refine ⟨x :: post, FlowWalk.step edge hpost, by simp, ?_⟩
        rw [hsplit]
        simp only [List.length_cons, List.length_append]
        omega
      · rcases FlowWalk.exists_shorter_of_not_nodup hrest hrestNod with
          ⟨nodes', hwalk', hne', hlt'⟩
        refine ⟨x :: nodes', FlowWalk.step edge hwalk', by simp, ?_⟩
        simp only [List.length_cons]
        omega

theorem FlowWalk.exists_nodup_of_nonempty (A : Architecture) (srcRank : Nat) :
    ∀ (n : Nat) (u v : Id) (nodes : List Id), nodes.length = n →
      FlowWalk A srcRank u nodes v → nodes ≠ [] →
      ∃ nodes', FlowWalk A srcRank u nodes' v ∧ nodes'.Nodup ∧ nodes' ≠ [] ∧
        nodes'.length ≤ nodes.length := by
  intro n
  refine Nat.strongRecOn n (fun n ih u v nodes hlen hwalk hne => ?_)
  by_cases hnod : nodes.Nodup
  · exact ⟨nodes, hwalk, hnod, hne, Nat.le_refl _⟩
  · rcases FlowWalk.exists_shorter_of_not_nodup hwalk hnod with
      ⟨nodes', hwalk', hne', hlt'⟩
    have hlen' : nodes'.length < n := by omega
    rcases ih nodes'.length hlen' u v nodes' rfl hwalk' hne' with
      ⟨nodes'', hwalk'', hnod'', hne'', hle''⟩
    exact ⟨nodes'', hwalk'', hnod'', hne'', Nat.le_trans hle'' (Nat.le_of_lt hlt')⟩

theorem FlowWalk.nodes_mem_of_declared {A : Architecture} {srcRank : Nat}
    (hdecl : FlowEndpointsDeclared A) :
    ∀ {u v : Id} {nodes : List Id}, FlowWalk A srcRank u nodes v →
      u ∈ A.components →
        ∀ x ∈ nodes, x ∈ A.components
  | _, _, _, .here _, _, _, hx => by simp at hx
  | _, _, _, .step (v := x) (rest := rest) edge hrest, hu, y, hy => by
      have hxDecl : x ∈ A.components :=
        (flowEdgeSpec_endpoints_mem_components hdecl edge).2
      rcases List.mem_cons.mp hy with rfl | hyrest
      · exact hxDecl
      · exact FlowWalk.nodes_mem_of_declared hdecl hrest hxDecl y hyrest

/-- Under declared endpoints, any flow walk from a declared component can be
shortened to one of length at most `A.components.length + 1`. -/
theorem FlowReachesIn.exists_bounded_of_declared {A : Architecture}
    {srcRank : Nat} {u v : Id} {k : Nat} (hdecl : FlowEndpointsDeclared A)
    (hu : u ∈ A.components) (h : FlowReachesIn A srcRank k u v) :
    ∃ k', k' ≤ A.components.length + 1 ∧ FlowReachesIn A srcRank k' u v := by
  cases k with
  | zero =>
      exact ⟨0, Nat.zero_le _, h⟩
  | succ k0 =>
      rcases h.toFlowWalk with ⟨nodes, hlen, hwalk⟩
      have hnodesNonempty : nodes ≠ [] := by
        intro hnil
        rw [hnil] at hlen
        simp at hlen
      rcases FlowWalk.exists_nodup_of_nonempty A srcRank nodes.length u v nodes
          rfl hwalk hnodesNonempty with
        ⟨nodes', hwalk', hnod', _, hle'⟩
      have hsub : ∀ x, x ∈ nodes' → x ∈ A.components :=
        FlowWalk.nodes_mem_of_declared hdecl hwalk' hu
      have hlenNod : nodes'.length ≤ A.components.length :=
        nodup_length_le_of_forall_mem hnod' hsub
      exact ⟨nodes'.length, by omega, hwalk'.toFlowReachesIn⟩

/-- Unbounded non-interference: no flow walk of any length carries a classified
store's data from a direct reader to a component holding strictly lower
clearance. -/
def NonInterferenceSpec (A : Architecture) : Prop :=
  ∀ sc ∈ A.dataClassifications, ∀ (k : Nat) (u v : Id) (cl : DataClassification),
    u ∈ storeReaders A sc.store →
    FlowReachesIn A sc.classification.rank k u v →
    ClearanceForSpec A v (some cl) →
    ¬ cl.rank < sc.classification.rank

/-- **Unbounded Non-Interference Completeness**: under declared endpoints,
`ifcPolicyOk A = true` iff there is no flow walk of any length `k` carrying a
classified store's data to a lower-clearance component. -/
theorem ifcPolicyOk_eq_true_iff_nonInterference (A : Architecture)
    (hdecl : FlowEndpointsDeclared A) :
    ifcPolicyOk A = true ↔ NonInterferenceSpec A := by
  constructor
  · intro hok sc hsc k u v cl hreader hwalk hclear hrank
    have huDecl : u ∈ A.components := by
      have hreader' := hreader
      rw [mem_storeReaders_iff] at hreader'
      rcases hreader' with ⟨r, hr, _, hru⟩
      have hmem := hdecl.2.2 r hr
      rwa [hru] at hmem
    rcases hwalk.exists_bounded_of_declared hdecl huDecl with
      ⟨k', hkbound, hwalk'⟩
    have hviolMem :
        TransitiveFlowViolation.mk sc.store sc.classification v cl ∈
          transitiveFlowViolations A :=
      (mem_transitiveFlowViolations_iff A _).2
        ⟨sc, hsc, rfl, rfl, hclear, hrank, u, hreader, k', hkbound, hwalk'⟩
    have hnil : transitiveFlowViolations A = [] := by
      simpa [ifcPolicyOk, beq_iff_eq] using hok
    rw [hnil] at hviolMem
    simp at hviolMem
  · intro hnon
    have hnil : transitiveFlowViolations A = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro w hw
      rw [mem_transitiveFlowViolations_iff] at hw
      rcases hw with ⟨sc, hsc, _, _, hclear, hrank, u, hu, k, _, hwalk⟩
      exact hnon sc hsc k u w.sinkComponent w.sinkClearance hu hwalk hclear hrank
    simp [ifcPolicyOk, hnil]

end Architecture
