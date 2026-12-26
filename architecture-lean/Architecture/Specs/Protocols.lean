import Architecture.Semantics.Protocols
import Architecture.Specs.Security
import Architecture.Specs.Modules

namespace Architecture

/-! ## Independent specification of behavioral protocols

The specification layer restates the semantics in terms of declarative
relations (`FirstWhere` lookups, synchronous call edges, synchronous walks)
instead of list computations, and proves the bounded sync-deadlock search
complete for all positive-length synchronous cycles: for an architecture
whose synchronous connector endpoints are declared components, the bounded
search `hasSyncCycleFrom` flags exactly the components on a synchronous
call cycle of any positive length. -/

/-! ## Connector lookup -/

/-- The connector found by id, specified as the first connector with that id
in declaration order. -/
def ConnectorByIdLookup (A : Architecture) (cid : Id) : Option Connector → Prop
  | some k => FirstWhere (fun x : Connector => x.id = cid) A.connectors k
  | none => FirstMatch (fun x : Connector => x.id = cid) A.connectors none

theorem connectorById_eq_iff (A : Architecture) (cid : Id) (o : Option Connector) :
    connectorById A cid = o ↔ ConnectorByIdLookup A cid o := by
  unfold connectorById ConnectorByIdLookup
  cases o with
  | none => rw [find?_eq_none_iff_firstMatch]; simp [FirstMatch, beq_iff_eq]
  | some k =>
      rw [find?_eq_some_iff_firstWhere]
      constructor
      · rintro ⟨hid, pre, post, heq, hpre⟩
        refine ⟨by simpa [beq_iff_eq] using hid, pre, post, heq, ?_⟩
        intro x hx hxeq
        exact hpre x hx (by simpa [beq_iff_eq] using hxeq)
      · rintro ⟨hid, pre, post, heq, hpre⟩
        refine ⟨by simpa [beq_iff_eq] using hid, pre, post, heq, ?_⟩
        intro x hx hxeq
        exact hpre x hx (by simpa [beq_iff_eq] using hxeq)

/-! ## Non-idempotent at-least-once delivery -/

/-- Protocol `cp` demands at-least-once delivery without idempotency, and the
connector it names resolves to an asynchronous connector. -/
def NonIdempotentAsyncSpec (A : Architecture) (cid : Id) : Prop :=
  ∃ cp ∈ A.connectorProtocols, cp.connector = cid ∧
    cp.delivery = .atLeastOnce ∧ cp.idempotent = false ∧
      ∃ k, ConnectorByIdLookup A cid (some k) ∧ k.mode = .async

theorem nonIdempotentAsync_eq_true_iff (A : Architecture) (cp : ConnectorProtocol) :
    nonIdempotentAsync A cp = true ↔
      cp.delivery = .atLeastOnce ∧ cp.idempotent = false ∧
        ∃ k, ConnectorByIdLookup A cp.connector (some k) ∧ k.mode = .async := by
  cases hb : connectorById A cp.connector with
  | none =>
      constructor
      · intro h
        simp [nonIdempotentAsync, hb] at h
      · rintro ⟨-, -, k, hfw, -⟩
        have hsome := (connectorById_eq_iff A cp.connector (some k)).2 hfw
        rw [hb] at hsome
        simp at hsome
  | some k =>
      have hlookup : ConnectorByIdLookup A cp.connector (some k) :=
        (connectorById_eq_iff A cp.connector (some k)).1 hb
      simp only [nonIdempotentAsync, hb, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨hd, hi⟩, hmode⟩
        exact ⟨hd, by simpa using hi, k, hlookup, hmode⟩
      · rintro ⟨hd, hi, k', hk', hmode⟩
        have hkk : k' = k := by
          have h1 := (connectorById_eq_iff A cp.connector (some k')).2 hk'
          rw [hb] at h1
          injection h1 with hkk
          exact hkk.symm
        subst hkk
        exact ⟨⟨hd, by simp [hi]⟩, hmode⟩

theorem nonIdempotentViolationOf_eq_some_iff (A : Architecture)
    (cp : ConnectorProtocol) (v : ProtocolViolation) :
    nonIdempotentViolationOf A cp = some v ↔
      nonIdempotentAsync A cp = true ∧
        v = ProtocolViolation.nonIdempotentAtLeastOnce cp.connector := by
  unfold nonIdempotentViolationOf
  by_cases hb : nonIdempotentAsync A cp = true
  · simp only [hb, ↓reduceIte, Option.some.injEq]
    exact ⟨fun h => ⟨trivial, h.symm⟩, fun h => h.2.symm⟩
  · simp [hb]

theorem mem_nonIdempotentAtLeastOnceViolations_iff (A : Architecture)
    (v : ProtocolViolation) :
    v ∈ nonIdempotentAtLeastOnceViolations A ↔
      ∃ cid, v = ProtocolViolation.nonIdempotentAtLeastOnce cid ∧
        NonIdempotentAsyncSpec A cid := by
  unfold nonIdempotentAtLeastOnceViolations NonIdempotentAsyncSpec
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨cp, hcp, hsome⟩
    rw [nonIdempotentViolationOf_eq_some_iff] at hsome
    obtain ⟨htrue, hv⟩ := hsome
    rw [nonIdempotentAsync_eq_true_iff] at htrue
    obtain ⟨hd, hi, k, hfw, hmode⟩ := htrue
    exact ⟨cp.connector, hv, cp, hcp, rfl, hd, hi, k, hfw, hmode⟩
  · rintro ⟨cid, hv, cp, hcp, hc1, hd, hi, k, hfw, hmode⟩
    refine ⟨cp, hcp, ?_⟩
    rw [nonIdempotentViolationOf_eq_some_iff]
    have hfw' : ConnectorByIdLookup A cp.connector (some k) := by
      rw [hc1]
      exact hfw
    refine ⟨(nonIdempotentAsync_eq_true_iff A cp).2 ⟨hd, hi, k, hfw', hmode⟩, ?_⟩
    rw [hv, hc1]

/-! ## Saga compensation direction -/

/-- Saga compensation reverses the endpoints of connector `k`: the
compensator is called by the original server (`c2 = s1`) and calls back on
the original client (`s2 = c1`). -/
def CompensationReversesSpec (A : Architecture) (k comp : Connector) : Prop :=
  ∃ c1 s1 c2 s2,
    connectorClientComponent A k = some c1 ∧ connectorServerComponent A k = some s1 ∧
      connectorClientComponent A comp = some c2 ∧
        connectorServerComponent A comp = some s2 ∧ c2 = s1 ∧ s2 = c1

theorem compensationReversesEndpoints_eq_true_iff (A : Architecture)
    (k comp : Connector) :
    compensationReversesEndpoints A k comp = true ↔
      CompensationReversesSpec A k comp := by
  unfold compensationReversesEndpoints CompensationReversesSpec
  cases h1 : connectorClientComponent A k with
  | none => simp
  | some a =>
      cases h2 : connectorServerComponent A k with
      | none => simp
      | some b =>
          cases h3 : connectorClientComponent A comp with
          | none => simp
          | some c =>
              cases h4 : connectorServerComponent A comp with
              | none => simp
              | some d =>
                  constructor
                  · intro h
                    rw [Bool.and_eq_true] at h
                    exact ⟨a, b, c, d, rfl, rfl, rfl, rfl,
                      by simpa using h.1, by simpa using h.2⟩
                  · rintro ⟨a', b', c', d', e1, e2, e3, e4, f1, f2⟩
                    simp only [Option.some.injEq] at e1 e2 e3 e4
                    simp [e1, e2, e3, e4, f1, f2]

theorem compensationReversesEndpoints_eq_false_of_not_spec (A : Architecture)
    (k comp : Connector) (hnot : ¬ CompensationReversesSpec A k comp) :
    compensationReversesEndpoints A k comp = false := by
  by_cases hb : compensationReversesEndpoints A k comp = true
  · exact absurd ((compensationReversesEndpoints_eq_true_iff A k comp).1 hb) hnot
  · cases h : compensationReversesEndpoints A k comp with
    | false => rfl
    | true => exact absurd h hb

/-- Protocol `cp` names a compensating connector whose endpoints do not
reverse the endpoints of the connector `cp` refers to. -/
def InvalidCompensationPairSpec (A : Architecture) (cp : ConnectorProtocol)
    (p : Id × Id) : Prop :=
  p.1 = cp.connector ∧ cp.compensatingConnector = some p.2 ∧
    ∃ k, FirstWhere (fun x : Connector => x.id = cp.connector) A.connectors k ∧
      ∃ comp, FirstWhere (fun x : Connector => x.id = p.2) A.connectors comp ∧
        ¬ CompensationReversesSpec A k comp

theorem invalidCompensationPair_eq_some_iff (A : Architecture)
    (cp : ConnectorProtocol) (p : Id × Id) :
    invalidCompensationPair A cp = some p ↔
      InvalidCompensationPairSpec A cp p := by
  rcases p with ⟨p1, p2⟩
  unfold invalidCompensationPair InvalidCompensationPairSpec
  cases hcc : cp.compensatingConnector with
  | none => simp
  | some compId =>
      cases hk : connectorById A cp.connector with
      | none =>
          constructor
          · intro h
            simp at h
          · rintro ⟨-, -, k', hfw1', -⟩
            have hsome := (connectorById_eq_iff A cp.connector (some k')).2 hfw1'
            rw [hk] at hsome
            simp at hsome
      | some k =>
          have hfw1 : FirstWhere (fun x : Connector => x.id = cp.connector)
              A.connectors k := (connectorById_eq_iff A cp.connector (some k)).1 hk
          cases hcomp : connectorById A compId with
          | none =>
              constructor
              · intro h
                simp [hcomp] at h
              · rintro ⟨-, h2, -, -, comp', hfw2', -⟩
                have hp2 : p2 = compId := (Option.some.inj h2).symm
                rw [hp2] at hfw2'
                have hsome := (connectorById_eq_iff A compId (some comp')).2 hfw2'
                rw [hcomp] at hsome
                simp at hsome
          | some comp =>
              have hfw2 : FirstWhere (fun x : Connector => x.id = compId)
                  A.connectors comp :=
                (connectorById_eq_iff A compId (some comp)).1 hcomp
              by_cases hrev : compensationReversesEndpoints A k comp = true
              · have hspec : CompensationReversesSpec A k comp :=
                  (compensationReversesEndpoints_eq_true_iff A k comp).1 hrev
                simp only [hcomp, hrev, ↓reduceIte]
                constructor
                · intro h
                  simp at h
                · rintro ⟨h1, h2, k', hfw1', comp', hfw2', hnot'⟩
                  have hp2 : p2 = compId := (Option.some.inj h2).symm
                  rw [← hp2] at hfw2
                  have hkk : k' = k := firstWhere_unique hfw1' hfw1
                  have hcompEq : comp' = comp := firstWhere_unique hfw2' hfw2
                  subst hkk
                  subst hcompEq
                  exact absurd hspec hnot'
              · have hfalse : compensationReversesEndpoints A k comp = false :=
                  compensationReversesEndpoints_eq_false_of_not_spec A k comp (by
                    intro hspec
                    exact hrev ((compensationReversesEndpoints_eq_true_iff A k comp).2 hspec))
                have hnot : ¬ CompensationReversesSpec A k comp := by
                  intro hspec
                  exact hrev ((compensationReversesEndpoints_eq_true_iff A k comp).2 hspec)
                constructor
                · intro h
                  simp only [hcomp, hfalse, Bool.false_eq_true,
                    ↓reduceIte, Option.some.injEq] at h
                  obtain ⟨h1, h2⟩ : (p1 = cp.connector ∧ compId = p2) := by
                    simp only [Prod.mk.injEq] at h
                    exact ⟨h.1.symm, h.2⟩
                  have hfw2' : FirstWhere (fun x : Connector => x.id = p2)
                      A.connectors comp := by
                    rw [← h2]
                    exact hfw2
                  exact ⟨h1, by rw [h2], k, hfw1, comp, hfw2', hnot⟩
                · rintro ⟨h1, h2, k', hfw1', comp', hfw2', hnot'⟩
                  have hp2 : p2 = compId := (Option.some.inj h2).symm
                  rw [← hp2] at hfw2
                  have hkk : k' = k := firstWhere_unique hfw1' hfw1
                  have hcompEq : comp' = comp := firstWhere_unique hfw2' hfw2
                  subst hkk
                  subst hcompEq
                  simp only [hcomp, hfalse, Bool.false_eq_true,
                    ↓reduceIte, Option.some.injEq]
                  have h1' : p1 = cp.connector := h1
                  rw [h1', hp2]

/-- Connector protocol `cp` (for connector `c1`) declares compensator `c2`,
both connectors resolve, and the compensator does not reverse the endpoints
of the connector. -/
def InvalidCompensationSpec (A : Architecture) (c1 c2 : Id) : Prop :=
  ∃ cp ∈ A.connectorProtocols, cp.connector = c1 ∧
    cp.compensatingConnector = some c2 ∧
      ∃ k, FirstWhere (fun x : Connector => x.id = c1) A.connectors k ∧
        ∃ comp, FirstWhere (fun x : Connector => x.id = c2) A.connectors comp ∧
          ¬ CompensationReversesSpec A k comp

theorem invalidCompensationViolationOf_eq_some_iff (A : Architecture)
    (cp : ConnectorProtocol) (v : ProtocolViolation) :
    invalidCompensationViolationOf A cp = some v ↔
      ∃ p, invalidCompensationPair A cp = some p ∧
        v = ProtocolViolation.invalidCompensationDirection p.1 p.2 := by
  unfold invalidCompensationViolationOf
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨p, hp, hv⟩
    exact ⟨p, hp, hv.symm⟩
  · rintro ⟨p, hp, hv⟩
    exact ⟨p, hp, hv.symm⟩

theorem mem_invalidCompensationViolations_iff (A : Architecture)
    (v : ProtocolViolation) :
    v ∈ invalidCompensationViolations A ↔
      ∃ c1 c2, v = ProtocolViolation.invalidCompensationDirection c1 c2 ∧
        InvalidCompensationSpec A c1 c2 := by
  unfold invalidCompensationViolations InvalidCompensationSpec
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨cp, hcp, hsome⟩
    rw [invalidCompensationViolationOf_eq_some_iff] at hsome
    rcases hsome with ⟨p, hp, hv⟩
    rw [invalidCompensationPair_eq_some_iff] at hp
    obtain ⟨h1, h2, k, hfw1, comp, hfw2, hnot⟩ := hp
    rcases p with ⟨c1, c2⟩
    have hfw1' : FirstWhere (fun x : Connector => x.id = c1) A.connectors k := by
      have h1' : c1 = cp.connector := h1
      rw [h1']
      exact hfw1
    exact ⟨c1, c2, hv, cp, hcp, h1.symm, h2, k, hfw1', comp, hfw2, hnot⟩
  · rintro ⟨c1, c2, hv, cp, hcp, hc1, hc2, k, hfw1, comp, hfw2, hnot⟩
    refine ⟨cp, hcp, ?_⟩
    rw [invalidCompensationViolationOf_eq_some_iff]
    refine ⟨(c1, c2), ?_, hv⟩
    rw [invalidCompensationPair_eq_some_iff]
    have hfw1' : FirstWhere (fun x : Connector => x.id = cp.connector)
        A.connectors k := by
      rw [hc1]
      exact hfw1
    exact ⟨hc1.symm, hc2, k, hfw1', comp, hfw2, hnot⟩

/-! ## Synchronous call graph and deadlock freedom -/

/-- `v` is the server component of a synchronous connector whose client
component is `u`. -/
def SyncCallEdge (A : Architecture) (u v : Id) : Prop :=
  ∃ k ∈ A.connectors, k.mode = .sync ∧
    connectorClientComponent A k = some u ∧ connectorServerComponent A k = some v

theorem mem_syncCallTargets_iff (A : Architecture) (u v : Id) :
    v ∈ syncCallTargets A u ↔ SyncCallEdge A u v := by
  unfold syncCallTargets SyncCallEdge
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, hval⟩
    rw [List.mem_filter] at hk
    obtain ⟨hkconn, hkmode⟩ := hk
    have hmode : k.mode = .sync := by simpa [beq_iff_eq] using hkmode
    unfold syncCallTargetOf at hval
    by_cases hclb : (connectorClientComponent A k == some u) = true
    · have hcl : connectorClientComponent A k = some u := by
        simpa [beq_iff_eq] using hclb
      simp only [hclb, ↓reduceIte] at hval
      exact ⟨k, hkconn, hmode, hcl, hval⟩
    · simp [hclb] at hval
  · rintro ⟨k, hk, hmode, hcl, hsr⟩
    refine ⟨k, ?_, ?_⟩
    · rw [List.mem_filter]
      exact ⟨hk, by simp [hmode]⟩
    · unfold syncCallTargetOf
      simp [hcl, hsr]

theorem mem_expandSync_iff (A : Architecture) (frontier : List Id) (v : Id) :
    v ∈ expandSync A frontier ↔ ∃ u ∈ frontier, SyncCallEdge A u v := by
  unfold expandSync
  rw [List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨u, hu, hv⟩
    exact ⟨u, hu, (mem_syncCallTargets_iff A u v).1 hv⟩
  · rintro ⟨u, hu, hedge⟩
    exact ⟨u, hu, (mem_syncCallTargets_iff A u v).2 hedge⟩

/-- A directed walk of `k` synchronous call steps from `u` to `v`. -/
inductive SyncReachesIn (A : Architecture) : Nat → Id → Id → Prop
  | zero {u : Id} : SyncReachesIn A 0 u u
  | succ {k : Nat} {u v w : Id} :
      SyncCallEdge A u v → SyncReachesIn A k v w → SyncReachesIn A (k+1) u w

theorem syncReachesIn_zero_iff {A : Architecture} {u v : Id} :
    SyncReachesIn A 0 u v ↔ u = v := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    subst h
    exact SyncReachesIn.zero

theorem syncReachesIn_succ_iff {A : Architecture} {k : Nat} {u v : Id} :
    SyncReachesIn A (k+1) u v ↔
      ∃ w, SyncCallEdge A u w ∧ SyncReachesIn A k w v := by
  constructor
  · intro h
    cases h with
    | succ hedge hpath => exact ⟨_, hedge, hpath⟩
  · rintro ⟨w, hedge, hpath⟩
    exact SyncReachesIn.succ hedge hpath

theorem mem_syncReachableWithin_iff (A : Architecture) (n : Nat)
    (frontier : List Id) (x : Id) :
    x ∈ syncReachableWithin A n frontier ↔
      ∃ f ∈ frontier, ∃ k, k ≤ n ∧ SyncReachesIn A k f x := by
  induction n generalizing frontier with
  | zero =>
      rw [syncReachableWithin]
      rw [List.mem_eraseDups]
      constructor
      · intro hx
        exact ⟨x, hx, 0, Nat.le_refl 0, SyncReachesIn.zero⟩
      · rintro ⟨f, hf, k, hk, hpath⟩
        have hk0 : k = 0 := Nat.le_zero.mp hk
        subst hk0
        rw [syncReachesIn_zero_iff] at hpath
        subst hpath
        exact hf
  | succ n ih =>
      rw [syncReachableWithin]
      rw [List.mem_eraseDups, List.mem_append]
      constructor
      · rintro (hx | hx)
        · rw [List.mem_eraseDups] at hx
          exact ⟨x, hx, 0, Nat.zero_le (n+1), SyncReachesIn.zero⟩
        · rw [ih] at hx
          rcases hx with ⟨f', hf', k, hk, hpath⟩
          rw [mem_expandSync_iff] at hf'
          rcases hf' with ⟨f, hf, hedge⟩
          refine ⟨f, hf, k+1, Nat.succ_le_succ hk, ?_⟩
          exact SyncReachesIn.succ hedge hpath
      · rintro ⟨f, hf, k, hk, hpath⟩
        cases k with
        | zero =>
            rw [syncReachesIn_zero_iff] at hpath
            subst hpath
            exact Or.inl (by rwa [List.mem_eraseDups])
        | succ k' =>
            rw [syncReachesIn_succ_iff] at hpath
            rcases hpath with ⟨v, hedge, hrest⟩
            have hk' : k' ≤ n := Nat.le_of_succ_le_succ hk
            refine Or.inr ?_
            rw [ih]
            refine ⟨v, ?_, k', hk', hrest⟩
            rw [mem_expandSync_iff]
            exact ⟨f, hf, hedge⟩

/-- There is a synchronous walk returning to `c` in at most the check's
bounded number of steps. -/
def HasSyncCycleFromSpec (A : Architecture) (c : Id) : Prop :=
  ∃ k, 1 ≤ k ∧ k ≤ A.components.length + 2 ∧ SyncReachesIn A k c c

theorem hasSyncCycleFrom_eq_true_iff (A : Architecture) (c : Id) :
    hasSyncCycleFrom A c = true ↔ HasSyncCycleFromSpec A c := by
  unfold hasSyncCycleFrom HasSyncCycleFromSpec
  rw [List.contains_iff_mem, mem_syncReachableWithin_iff]
  constructor
  · rintro ⟨f, hf, k, hk, hpath⟩
    rcases (mem_expandSync_iff A [c] f).1 hf with ⟨u, hu, hedge⟩
    simp only [List.mem_singleton] at hu
    subst hu
    refine ⟨k+1, by omega, by omega, ?_⟩
    exact SyncReachesIn.succ hedge hpath
  · rintro ⟨k, hk1, hkmax, hpath⟩
    cases k with
    | zero => omega
    | succ k' =>
        rw [syncReachesIn_succ_iff] at hpath
        rcases hpath with ⟨v, hedge, hrest⟩
        have hk' : k' ≤ A.components.length + 1 := by omega
        refine ⟨v, ?_, k', hk', hrest⟩
        rw [mem_expandSync_iff]
        exact ⟨c, by simp, hedge⟩

/-- Every synchronous connector endpoint is a declared component. -/
def SyncEdgesDeclared (A : Architecture) : Prop :=
  ∀ k ∈ A.connectors, ∀ u v,
    connectorClientComponent A k = some u → connectorServerComponent A k = some v →
      u ∈ A.components ∧ v ∈ A.components

theorem SyncCallEdge.declared {A : Architecture} (hedges : SyncEdgesDeclared A)
    {u v : Id} (hedge : SyncCallEdge A u v) : u ∈ A.components ∧ v ∈ A.components := by
  unfold SyncCallEdge at hedge
  rcases hedge with ⟨k, hk, -, hcl, hsr⟩
  exact hedges k hk u v hcl hsr

/-! ### Walks and cycle shortening -/

/-- A synchronous walk recorded as an explicit list of intermediate nodes. -/
inductive SyncWalk (A : Architecture) : Id → List Id → Id → Prop
  | here (u : Id) : SyncWalk A u [] u
  | step {u v w : Id} {rest : List Id} :
      SyncCallEdge A u v → SyncWalk A v rest w → SyncWalk A u (v :: rest) w

theorem SyncWalk.toSyncReachesIn {A : Architecture} {u v : Id} {nodes : List Id}
    (h : SyncWalk A u nodes v) : SyncReachesIn A nodes.length u v := by
  induction h with
  | here u => exact SyncReachesIn.zero
  | step edge hrest ih => exact SyncReachesIn.succ edge ih

theorem SyncReachesIn.toSyncWalk {A : Architecture} {u v : Id} {k : Nat}
    (h : SyncReachesIn A k u v) :
    ∃ nodes, nodes.length = k ∧ SyncWalk A u nodes v := by
  induction h with
  | zero => exact ⟨[], rfl, SyncWalk.here _⟩
  | succ edge hrest ih =>
      rcases ih with ⟨nodes, hlen, hwalk⟩
      exact ⟨_, by simp [hlen], SyncWalk.step edge hwalk⟩

theorem SyncWalk.append {A : Architecture} :
    ∀ {u v w : Id} {xs ys : List Id},
      SyncWalk A u xs v → SyncWalk A v ys w → SyncWalk A u (xs ++ ys) w := by
  intro u v w xs ys h1 h2
  induction h1 generalizing ys w with
  | here => simpa using h2
  | step edge hrest ih =>
      exact SyncWalk.step edge (ih h2)

theorem SyncWalk.split_at {A : Architecture} {u w x : Id} {pre post : List Id}
    (h : SyncWalk A u (pre ++ x :: post) w) :
    ∃ _hpre : SyncWalk A u (pre ++ [x]) x, SyncWalk A x post w := by
  induction pre generalizing u with
  | nil =>
      cases h with
      | step edge hrest =>
          exact ⟨SyncWalk.step edge (SyncWalk.here x), hrest⟩
  | cons y pre' ih =>
      cases h with
      | step edge hrest =>
          rcases ih hrest with ⟨hpre, hpost⟩
          exact ⟨SyncWalk.step edge hpre, hpost⟩

theorem SyncWalk.exists_shorter_of_not_nodup {A : Architecture} :
    ∀ {u v : Id} {nodes : List Id}, SyncWalk A u nodes v → ¬ nodes.Nodup →
      ∃ nodes', SyncWalk A u nodes' v ∧ nodes' ≠ [] ∧ nodes'.length < nodes.length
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
        obtain ⟨_, hpost⟩ := SyncWalk.split_at hrest
        refine ⟨x :: post, SyncWalk.step edge hpost, by simp, ?_⟩
        rw [hsplit]
        simp only [List.length_cons, List.length_append]
        omega
      · rcases SyncWalk.exists_shorter_of_not_nodup hrest hrestNod with
          ⟨nodes', hwalk', hne', hlt'⟩
        refine ⟨x :: nodes', SyncWalk.step edge hwalk', by simp, ?_⟩
        simp only [List.length_cons]
        omega

theorem SyncWalk.exists_nodup_of_nonempty (A : Architecture) :
    ∀ (n : Nat) (u v : Id) (nodes : List Id), nodes.length = n →
      SyncWalk A u nodes v → nodes ≠ [] →
      ∃ nodes', SyncWalk A u nodes' v ∧ nodes'.Nodup ∧ nodes' ≠ [] ∧
        nodes'.length ≤ nodes.length := by
  intro n
  refine Nat.strongRecOn n (fun n ih u v nodes hlen hwalk hne => ?_)
  by_cases hnod : nodes.Nodup
  · exact ⟨nodes, hwalk, hnod, hne, Nat.le_refl _⟩
  · rcases SyncWalk.exists_shorter_of_not_nodup hwalk hnod with
      ⟨nodes', hwalk', hne', hlt'⟩
    have hlen' : nodes'.length < n := by omega
    rcases ih nodes'.length hlen' u v nodes' rfl hwalk' hne' with
      ⟨nodes'', hwalk'', hnod'', hne'', hle''⟩
    exact ⟨nodes'', hwalk'', hnod'', hne'', Nat.le_trans hle'' (Nat.le_of_lt hlt')⟩

theorem SyncWalk.nodes_mem_of_declared {A : Architecture}
    (hedges : SyncEdgesDeclared A) :
    ∀ {u v : Id} {nodes : List Id}, SyncWalk A u nodes v →
      u ∈ A.components → ∀ x ∈ nodes, x ∈ A.components
  | _, _, _, .here _, _, _, hx => by simp at hx
  | _, _, _, .step (v := x) (rest := rest) edge hrest, _, y, hy => by
      have hxDecl : x ∈ A.components :=
        (edge.declared hedges).2
      rcases List.mem_cons.mp hy with rfl | hyrest
      · exact hxDecl
      · exact SyncWalk.nodes_mem_of_declared hedges hrest hxDecl y hyrest

/-! ### Unbounded sync deadlock-freedom completeness -/

/-- There is a synchronous walk returning to `c` in some positive number of
steps (no bound). -/
def HasSyncCycleSpec (A : Architecture) (c : Id) : Prop :=
  ∃ k, 1 ≤ k ∧ SyncReachesIn A k c c

/-- **Unbounded sync deadlock-freedom completeness.** For an architecture
whose synchronous connector endpoints are declared components, the bounded
search `hasSyncCycleFrom` finds every positive-length synchronous call cycle
from `c`, and conversely. -/
theorem hasSyncCycleFrom_iff_cycle (A : Architecture) (c : Id)
    (hedges : SyncEdgesDeclared A)
    (hc : c ∈ A.components) :
    hasSyncCycleFrom A c = true ↔ HasSyncCycleSpec A c := by
  rw [hasSyncCycleFrom_eq_true_iff]
  constructor
  · rintro ⟨k, hk1, -, hpath⟩
    exact ⟨k, hk1, hpath⟩
  · rintro ⟨k, hk1, hpath⟩
    rcases SyncReachesIn.toSyncWalk hpath with ⟨nodes, hlen, hwalk⟩
    have hnodesNonempty : nodes ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      simp at hlen
      omega
    rcases SyncWalk.exists_nodup_of_nonempty A nodes.length c c nodes rfl hwalk
      hnodesNonempty with ⟨nodes', hwalk', hnod', hne', hle⟩
    have hsub : ∀ x, x ∈ nodes' → x ∈ A.components :=
      SyncWalk.nodes_mem_of_declared hedges hwalk' hc
    have hlenNod : nodes'.length ≤ A.components.length :=
      nodup_length_le_of_forall_mem hnod' hsub
    have hk1' : 1 ≤ nodes'.length := by
      cases nodes' with
      | nil => exact absurd rfl hne'
      | cons _ _ => simp
    have hkBound : nodes'.length ≤ A.components.length + 2 := by omega
    refine ⟨nodes'.length, hk1', hkBound, ?_⟩
    exact SyncWalk.toSyncReachesIn hwalk'

/-! ## Combined protocol policy -/

/-- `c` is a declared component lying on a synchronous call cycle within the
bounded search horizon. -/
def CyclicComponentSpec (A : Architecture) (c : Id) : Prop :=
  c ∈ A.components ∧ HasSyncCycleFromSpec A c

theorem mem_syncDeadlockComponents_iff (A : Architecture) (c : Id) :
    c ∈ syncDeadlockComponents A ↔ CyclicComponentSpec A c := by
  unfold syncDeadlockComponents CyclicComponentSpec
  rw [List.mem_filter]
  simp only [hasSyncCycleFrom_eq_true_iff]

theorem mem_syncDeadlockComponents_iff_cycle (A : Architecture) (c : Id)
    (hedges : SyncEdgesDeclared A) (hc : c ∈ A.components) :
    c ∈ syncDeadlockComponents A ↔ HasSyncCycleSpec A c := by
  rw [mem_syncDeadlockComponents_iff]
  constructor
  · rintro ⟨_, hbounded⟩
    exact (hasSyncCycleFrom_iff_cycle A c hedges hc).1
      ((hasSyncCycleFrom_eq_true_iff A c).2 hbounded)
  · intro hcyc
    refine ⟨hc, ?_⟩
    exact (hasSyncCycleFrom_eq_true_iff A c).1
      ((hasSyncCycleFrom_iff_cycle A c hedges hc).2 hcyc)

/-- A violation is either a non-idempotent at-least-once delivery, an
invalid saga compensation direction, or a sync deadlock cycle on a declared
component. -/
def ProtocolViolationSpec (A : Architecture) (v : ProtocolViolation) : Prop :=
  (∃ cid, v = ProtocolViolation.nonIdempotentAtLeastOnce cid ∧
    NonIdempotentAsyncSpec A cid) ∨
    (∃ c1 c2, v = ProtocolViolation.invalidCompensationDirection c1 c2 ∧
      InvalidCompensationSpec A c1 c2) ∨
      (∃ c, v = ProtocolViolation.syncDeadlockCycle c ∧ CyclicComponentSpec A c)

theorem mem_protocolViolations_iff (A : Architecture) (v : ProtocolViolation) :
    v ∈ protocolViolations A ↔ ProtocolViolationSpec A v := by
  unfold protocolViolations ProtocolViolationSpec
  rw [List.mem_append, List.mem_append, List.mem_map]
  simp only [mem_nonIdempotentAtLeastOnceViolations_iff,
    mem_invalidCompensationViolations_iff, mem_syncDeadlockComponents_iff]
  constructor
  · rintro ((h | h) | ⟨c, hc, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨c, rfl, hc⟩)
  · rintro (⟨cid, rfl, h⟩ | ⟨c1, c2, rfl, h⟩ | ⟨c, rfl, h⟩)
    · exact Or.inl (Or.inl ⟨cid, rfl, h⟩)
    · exact Or.inl (Or.inr ⟨c1, c2, rfl, h⟩)
    · exact Or.inr ⟨c, h, rfl⟩

/-- The protocol policy holds: no protocol violation of any of the three
kinds exists. -/
def ProtocolsOkSpec (A : Architecture) : Prop :=
  ∀ v, ¬ ProtocolViolationSpec A v

theorem protocolsOk_eq_true_iff (A : Architecture) :
    protocolsOk A = true ↔ ProtocolsOkSpec A := by
  unfold protocolsOk ProtocolsOkSpec
  simp only [beq_iff_eq]
  constructor
  · intro h v hv
    exact List.eq_nil_iff_forall_not_mem.1 h v ((mem_protocolViolations_iff A v).2 hv)
  · intro h
    refine List.eq_nil_iff_forall_not_mem.2 ?_
    intro v hv
    exact h v ((mem_protocolViolations_iff A v).1 hv)

/-- Under declared synchronous endpoints, the protocol policy holds exactly
when no connector protocol is non-idempotent at-least-once, no saga
compensator points the wrong way, and no declared component lies on a
positive-length synchronous call cycle. -/
theorem protocolsOk_eq_true_iff_of_declared (A : Architecture)
    (hsync : SyncEdgesDeclared A) :
    protocolsOk A = true ↔
      (∀ v, ¬ ∃ cid, v = ProtocolViolation.nonIdempotentAtLeastOnce cid ∧
        NonIdempotentAsyncSpec A cid) ∧
        (∀ v, ¬ ∃ c1 c2, v = ProtocolViolation.invalidCompensationDirection c1 c2 ∧
          InvalidCompensationSpec A c1 c2) ∧
          (∀ c, c ∈ A.components → ¬ HasSyncCycleSpec A c) := by
  rw [protocolsOk_eq_true_iff]
  unfold ProtocolsOkSpec ProtocolViolationSpec
  constructor
  · intro h
    refine ⟨fun v hv => h v (Or.inl hv), fun v hv => h v (Or.inr (Or.inl hv)), ?_⟩
    intro c hc hcycle
    exact h _ (Or.inr (Or.inr ⟨c, rfl, show CyclicComponentSpec A c from
      ⟨hc, (hasSyncCycleFrom_eq_true_iff A c).1
        ((hasSyncCycleFrom_iff_cycle A c hsync hc).2 hcycle)⟩⟩))
  · rintro ⟨h1, h2, h3⟩ v hv
    rcases hv with ⟨cid, rfl, h⟩ | ⟨c1, c2, rfl, h⟩ | ⟨c, rfl, hc⟩
    · exact h1 _ ⟨cid, rfl, h⟩
    · exact h2 _ ⟨c1, c2, rfl, h⟩
    · obtain ⟨hc1, hc2⟩ := hc
      exact h3 c hc1 ((hasSyncCycleFrom_iff_cycle A c hsync hc1).1
        ((hasSyncCycleFrom_eq_true_iff A c).2 hc2))

end Architecture
