import Architecture.Semantics.Security
import Architecture.Specs.Common

namespace Architecture

def ClearanceForSpec (A : Architecture) (c : Id) :
    Option DataClassification → Prop
  | some h =>
      ∃ x : ComponentClearance,
        FirstWhere (fun y : ComponentClearance => y.component = c)
          A.componentClearances x ∧ x.clearance = h
  | none =>
      FirstMatch (fun y : ComponentClearance => y.component = c)
        A.componentClearances none

def ClassificationForStoreSpec (A : Architecture) (s : Id) :
    Option DataClassification → Prop
  | some k =>
      ∃ x : StoreClassification,
        FirstWhere (fun y : StoreClassification => y.store = s)
          A.dataClassifications x ∧ x.classification = k
  | none =>
      FirstMatch (fun y : StoreClassification => y.store = s)
        A.dataClassifications none

def ZoneOfComponentSpec (A : Architecture) (c : Id) : Option Id → Prop
  | some z =>
      ∃ x : ComponentZone,
        FirstWhere (fun y : ComponentZone => y.component = c)
          A.componentZones x ∧ x.zone = z
  | none =>
      FirstMatch (fun y : ComponentZone => y.component = c)
        A.componentZones none

def PortOwnerComponentSpec (A : Architecture) (port : Id) : Option Id → Prop
  | some c =>
      ∃ p : Port,
        FirstWhere (fun x : Port => x.id = port) A.ports p ∧ p.owner = c
  | none => FirstMatch (fun x : Port => x.id = port) A.ports none

def TrustZoneLevelSpec (A : Architecture) (z : Id) : Option Nat → Prop
  | some t =>
      ∃ tz : TrustZone,
        FirstWhere (fun x : TrustZone => x.id = z) A.trustZones tz ∧
          tz.trustLevel = t
  | none => FirstMatch (fun x : TrustZone => x.id = z) A.trustZones none

def TrustLevelOfComponentSpec (A : Architecture) (c : Id) : Option Nat → Prop
  | some t =>
      ∃ z, ZoneOfComponentSpec A c (some z) ∧
        TrustZoneLevelSpec A z (some t)
  | none =>
      (∀ z, ZoneOfComponentSpec A c (some z) → False) ∨
        ∃ z, ZoneOfComponentSpec A c (some z) ∧
          TrustZoneLevelSpec A z none

def DataAccessFindingSpec (A : Architecture) (v : DataAccessViolation) : Prop :=
  ClearanceForSpec A v.component (some v.held) ∧
    ClassificationForStoreSpec A v.store (some v.required) ∧
    v.held.rank < v.required.rank ∧
    ((∃ w ∈ A.writes, w.writer = v.component ∧ w.store = v.store) ∨
      (∃ r ∈ A.reads, r.reader = v.component ∧ r.store = v.store))

def ConnectorClientSpec (A : Architecture) (k : Connector) : Option Id → Prop :=
  PortOwnerComponentSpec A k.client

def ConnectorServerSpec (A : Architecture) (k : Connector) : Option Id → Prop :=
  PortOwnerComponentSpec A k.server

def ConnectorCrossZoneSpec (A : Architecture) (k : Connector) : Prop :=
  ∃ client server,
    ConnectorClientSpec A k (some client) ∧
      ConnectorServerSpec A k (some server) ∧
      ∃ z1 z2, ZoneOfComponentSpec A client (some z1) ∧
        ZoneOfComponentSpec A server (some z2) ∧ z1 ≠ z2

def GatewayApprovedSpec (A : Architecture) (connector : Id) : Prop :=
  ∃ g ∈ A.zoneGateways,
    g.connector = connector ∧ g.approved = true ∧
      ∃ approver expiry,
        g.approver = some approver ∧ g.expiresAt = some expiry ∧
          (∃ p ∈ A.principals, p.id = approver) ∧ A.asOf ≤ expiry

def ConnectorDowngradeSpec (A : Architecture) (k : Connector) : Prop :=
  ∃ client server,
    ConnectorClientSpec A k (some client) ∧
      ConnectorServerSpec A k (some server) ∧
      ∃ tc ts, TrustLevelOfComponentSpec A client (some tc) ∧
        TrustLevelOfComponentSpec A server (some ts) ∧ tc > ts

def UnauthorizedCrossZoneSpec (A : Architecture) (cid : Id) : Prop :=
  ∃ k ∈ A.connectors, k.id = cid ∧ ConnectorCrossZoneSpec A k ∧
    (¬ GatewayApprovedSpec A k.id ∨ ConnectorDowngradeSpec A k)

def SecurityPolicyOkSpec (A : Architecture) : Prop :=
  (∀ v, ¬ DataAccessFindingSpec A v) ∧
    (∀ cid, ¬ UnauthorizedCrossZoneSpec A cid)

theorem clearanceFor_eq_iff (A : Architecture) (c : Id)
    (o : Option DataClassification) :
    clearanceFor A c = o ↔ ClearanceForSpec A c o := by
  unfold clearanceFor ClearanceForSpec
  cases o with
  | none =>
      rw [Option.map_eq_none_iff, find?_eq_none_iff_firstMatch]
      simp [FirstMatch, beq_iff_eq]
  | some h =>
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hfw := (find?_eq_some_iff_firstWhere
          (p := fun y : ComponentClearance => y.component == c)
          (l := A.componentClearances) (a := x)).1 hx
        exact ⟨x, by simpa [beq_iff_eq] using hfw, rfl⟩
      · rintro ⟨x, hfw, rfl⟩
        refine ⟨x, ?_, rfl⟩
        exact (find?_eq_some_iff_firstWhere
          (p := fun y : ComponentClearance => y.component == c)
          (l := A.componentClearances) (a := x)).2
          (by simpa [beq_iff_eq] using hfw)

theorem classificationForStore_eq_iff (A : Architecture) (s : Id)
    (o : Option DataClassification) :
    classificationForStore A s = o ↔ ClassificationForStoreSpec A s o := by
  unfold classificationForStore ClassificationForStoreSpec
  cases o with
  | none =>
      rw [Option.map_eq_none_iff, find?_eq_none_iff_firstMatch]
      simp [FirstMatch, beq_iff_eq]
  | some k =>
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hfw := (find?_eq_some_iff_firstWhere
          (p := fun y : StoreClassification => y.store == s)
          (l := A.dataClassifications) (a := x)).1 hx
        exact ⟨x, by simpa [beq_iff_eq] using hfw, rfl⟩
      · rintro ⟨x, hfw, rfl⟩
        refine ⟨x, ?_, rfl⟩
        exact (find?_eq_some_iff_firstWhere
          (p := fun y : StoreClassification => y.store == s)
          (l := A.dataClassifications) (a := x)).2
          (by simpa [beq_iff_eq] using hfw)

theorem zoneOfComponent_eq_iff (A : Architecture) (c : Id) (o : Option Id) :
    zoneOfComponent A c = o ↔ ZoneOfComponentSpec A c o := by
  unfold zoneOfComponent ZoneOfComponentSpec
  cases o with
  | none =>
      rw [Option.map_eq_none_iff, find?_eq_none_iff_firstMatch]
      simp [FirstMatch, beq_iff_eq]
  | some z =>
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hfw := (find?_eq_some_iff_firstWhere
          (p := fun y : ComponentZone => y.component == c)
          (l := A.componentZones) (a := x)).1 hx
        exact ⟨x, by simpa [beq_iff_eq] using hfw, rfl⟩
      · rintro ⟨x, hfw, rfl⟩
        refine ⟨x, ?_, rfl⟩
        exact (find?_eq_some_iff_firstWhere
          (p := fun y : ComponentZone => y.component == c)
          (l := A.componentZones) (a := x)).2
          (by simpa [beq_iff_eq] using hfw)

theorem portOwnerComponent_eq_iff (A : Architecture) (port : Id) (o : Option Id) :
    portOwnerComponent A port = o ↔ PortOwnerComponentSpec A port o := by
  unfold portOwnerComponent PortOwnerComponentSpec
  cases o with
  | none =>
      rw [Option.map_eq_none_iff, find?_eq_none_iff_firstMatch]
      simp [FirstMatch, beq_iff_eq]
  | some c =>
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨p, hp, rfl⟩
        have hfw := (find?_eq_some_iff_firstWhere
          (p := fun y : Port => y.id == port)
          (l := A.ports) (a := p)).1 hp
        exact ⟨p, by simpa [beq_iff_eq] using hfw, rfl⟩
      · rintro ⟨p, hfw, rfl⟩
        refine ⟨p, ?_, rfl⟩
        exact (find?_eq_some_iff_firstWhere
          (p := fun y : Port => y.id == port)
          (l := A.ports) (a := p)).2
          (by simpa [beq_iff_eq] using hfw)

theorem trustZoneLevel_eq_iff (A : Architecture) (z : Id) (o : Option Nat) :
    (A.trustZones.find? (fun t => t.id == z)).map TrustZone.trustLevel = o ↔
      TrustZoneLevelSpec A z o := by
  unfold TrustZoneLevelSpec
  cases o with
  | none =>
      rw [Option.map_eq_none_iff, find?_eq_none_iff_firstMatch]
      simp [FirstMatch, beq_iff_eq]
  | some t =>
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨tz, htz, rfl⟩
        have hfw := (find?_eq_some_iff_firstWhere
          (p := fun y : TrustZone => y.id == z)
          (l := A.trustZones) (a := tz)).1 htz
        exact ⟨tz, by simpa [beq_iff_eq] using hfw, rfl⟩
      · rintro ⟨tz, hfw, rfl⟩
        refine ⟨tz, ?_, rfl⟩
        exact (find?_eq_some_iff_firstWhere
          (p := fun y : TrustZone => y.id == z)
          (l := A.trustZones) (a := tz)).2
          (by simpa [beq_iff_eq] using hfw)

theorem zoneOfComponent_some_unique {A : Architecture} {c z1 z2 : Id}
    (h1 : ZoneOfComponentSpec A c (some z1))
    (h2 : ZoneOfComponentSpec A c (some z2)) : z1 = z2 := by
  rcases h1 with ⟨x1, hfw1, hz1⟩
  rcases h2 with ⟨x2, hfw2, hz2⟩
  have hx := firstWhere_unique hfw1 hfw2
  rw [← hz1, ← hz2, hx]

theorem clearance_some_unique {A : Architecture} {cid : Id}
    {h1 h2 : DataClassification}
    (a : ClearanceForSpec A cid (some h1)) (b : ClearanceForSpec A cid (some h2)) :
    h1 = h2 := by
  rcases a with ⟨x1, hfw1, hx1⟩
  rcases b with ⟨x2, hfw2, hx2⟩
  have hx := firstWhere_unique hfw1 hfw2
  rw [← hx1, ← hx2, hx]

theorem classification_some_unique {A : Architecture} {sid : Id}
    {k1 k2 : DataClassification}
    (a : ClassificationForStoreSpec A sid (some k1))
    (b : ClassificationForStoreSpec A sid (some k2)) : k1 = k2 := by
  rcases a with ⟨x1, hfw1, hx1⟩
  rcases b with ⟨x2, hfw2, hx2⟩
  have hx := firstWhere_unique hfw1 hfw2
  rw [← hx1, ← hx2, hx]

theorem portOwnerSomeUnique {A : Architecture} {port c1 c2 : Id}
    (h1 : PortOwnerComponentSpec A port (some c1))
    (h2 : PortOwnerComponentSpec A port (some c2)) : c1 = c2 := by
  rcases h1 with ⟨p1, f1, o1⟩
  rcases h2 with ⟨p2, f2, o2⟩
  have hp := firstWhere_unique f1 f2
  rw [← o1, ← o2, hp]

theorem trustLevelOfComponent_eq_iff (A : Architecture) (c : Id) (o : Option Nat) :
    trustLevelOfComponent A c = o ↔ TrustLevelOfComponentSpec A c o := by
  unfold trustLevelOfComponent TrustLevelOfComponentSpec
  cases hz : zoneOfComponent A c with
  | none =>
      cases o with
      | none =>
          constructor
          · intro _
            exact Or.inl (fun z hz' => by
              have heq := (zoneOfComponent_eq_iff A c (some z)).2 hz'
              rw [hz] at heq
              simp at heq)
          · intro _; rfl
      | some t =>
          constructor
          · intro h; simp at h
          · rintro ⟨z, hz', _⟩
            have heq := (zoneOfComponent_eq_iff A c (some z)).2 hz'
            rw [hz] at heq
            simp at heq
  | some z =>
      have hzspec := (zoneOfComponent_eq_iff A c (some z)).1 hz
      cases o with
      | none =>
          constructor
          · intro h
            exact Or.inr ⟨z, hzspec, (trustZoneLevel_eq_iff A z none).1 h⟩
          · intro h
            rcases h with (hno | ⟨z', hz', hnone⟩)
            · exact absurd hzspec (hno z)
            · have hzEq := zoneOfComponent_some_unique hz' hzspec
              have hnone' : TrustZoneLevelSpec A z none := by
                rw [← hzEq]; exact hnone
              exact (trustZoneLevel_eq_iff A z none).2 hnone'
      | some t =>
          constructor
          · intro h
            rcases (trustZoneLevel_eq_iff A z (some t)).1 h with ⟨tz, hfw, ht⟩
            exact ⟨z, hzspec, ⟨tz, hfw, ht⟩⟩
          · rintro ⟨z', hz', hlevel⟩
            have hzEq := zoneOfComponent_some_unique hz' hzspec
            have hlevel' : TrustZoneLevelSpec A z (some t) := by
              rw [← hzEq]; exact hlevel
            exact (trustZoneLevel_eq_iff A z (some t)).2 hlevel'

end Architecture

namespace Architecture.SecurityProof

open Architecture

theorem dataAccessViolationFor_eq_some_iff (A : Architecture) (component store : Id)
    (v : DataAccessViolation) :
    dataAccessViolationFor A component store = some v ↔
      v.component = component ∧ v.store = store ∧
        ClearanceForSpec A component (some v.held) ∧
        ClassificationForStoreSpec A store (some v.required) ∧
        v.held.rank < v.required.rank := by
  unfold dataAccessViolationFor
  cases hcl : clearanceFor A component with
  | none =>
      have hclNone := (clearanceFor_eq_iff A component none).1 hcl
      constructor
      · intro h; simp [hcl] at h
      · rintro ⟨_, _, hheld, _, _⟩
        have hsome := (clearanceFor_eq_iff A component (some v.held)).2 hheld
        rw [hcl] at hsome
        simp at hsome
  | some held =>
      have hheld := (clearanceFor_eq_iff A component (some held)).1 hcl
      cases hcs : classificationForStore A store with
      | none =>
          have hcsNone := (classificationForStore_eq_iff A store none).1 hcs
          constructor
          · intro h; simp [hcl, hcs] at h
          · rintro ⟨_, _, _, hreq, _⟩
            have hsome := (classificationForStore_eq_iff A store (some v.required)).2 hreq
            rw [hcs] at hsome
            simp at hsome
      | some required =>
          have hreq := (classificationForStore_eq_iff A store (some required)).1 hcs
          by_cases hr : held.rank < required.rank
          · simp only [hr, ↓reduceIte, Option.some.injEq]
            constructor
            · intro hv
              subst hv
              exact ⟨rfl, rfl, hheld, hreq, hr⟩
            · rintro ⟨hcomp, hstore, hvheld, hvreq, hlt⟩
              have heqHeld : v.held = held := clearance_some_unique hvheld hheld
              have heqReq : v.required = required := classification_some_unique hvreq hreq
              rcases v with ⟨vc, vs, vh, vr⟩
              simp only at hcomp hstore heqHeld heqReq
              subst hcomp; subst hstore; subst heqHeld; subst heqReq
              rfl
          · simp only [hr, Bool.false_eq_true, ↓reduceIte]
            constructor
            · intro h; simp at h
            · rintro ⟨_, _, hvheld, hvreq, hlt⟩
              have heqHeld : v.held = held := clearance_some_unique hvheld hheld
              have heqReq : v.required = required := classification_some_unique hvreq hreq
              rw [heqHeld, heqReq] at hlt
              exact absurd hlt hr

theorem mem_dataAccessViolations_iff (A : Architecture) (v : DataAccessViolation) :
    v ∈ dataAccessViolations A ↔ DataAccessFindingSpec A v := by
  unfold dataAccessViolations DataAccessFindingSpec
  rw [List.mem_append, List.mem_filterMap, List.mem_filterMap]
  constructor
  · rintro (⟨w, hw, hsome⟩ | ⟨r, hr, hsome⟩)
    · have hspec := (dataAccessViolationFor_eq_some_iff A w.writer w.store v).1 hsome
      rcases hspec with ⟨hcomp, hstore, hheld, hreq, hlt⟩
      refine ⟨by simpa [hcomp] using hheld, by simpa [hstore] using hreq, hlt, ?_⟩
      left
      exact ⟨w, hw, hcomp.symm, hstore.symm⟩
    · have hspec := (dataAccessViolationFor_eq_some_iff A r.reader r.store v).1 hsome
      rcases hspec with ⟨hcomp, hstore, hheld, hreq, hlt⟩
      refine ⟨by simpa [hcomp] using hheld, by simpa [hstore] using hreq, hlt, ?_⟩
      right
      exact ⟨r, hr, hcomp.symm, hstore.symm⟩
  · rintro ⟨hheld, hreq, hlt, hedge⟩
    rcases hedge with ⟨w, hw, hcomp, hstore⟩ | ⟨r, hr, hcomp, hstore⟩
    · left
      refine ⟨w, hw, (dataAccessViolationFor_eq_some_iff A w.writer w.store v).2 ?_⟩
      refine ⟨hcomp.symm, hstore.symm, ?_, ?_, ?_⟩
      · simpa [hcomp] using hheld
      · simpa [hstore] using hreq
      · simpa [hcomp, hstore] using hlt
    · right
      refine ⟨r, hr, (dataAccessViolationFor_eq_some_iff A r.reader r.store v).2 ?_⟩
      refine ⟨hcomp.symm, hstore.symm, ?_, ?_, ?_⟩
      · simpa [hcomp] using hheld
      · simpa [hstore] using hreq
      · simpa [hcomp, hstore] using hlt

end Architecture.SecurityProof

namespace Architecture.SecurityProof

open Architecture

theorem connectorIsCrossZone_eq_true_iff (A : Architecture) (k : Connector) :
    connectorIsCrossZone A k = true ↔ ConnectorCrossZoneSpec A k := by
  unfold connectorIsCrossZone ConnectorCrossZoneSpec ConnectorClientSpec ConnectorServerSpec
  unfold connectorClientComponent connectorServerComponent
  cases hc : portOwnerComponent A k.client with
  | none =>
      have hcNone := (portOwnerComponent_eq_iff A k.client none).1 hc
      constructor
      · intro h; simp [hc] at h
      · rintro ⟨client, server, hcl, hsr, z1, z2, hz1', hz2', hne⟩
        have hsome := (portOwnerComponent_eq_iff A k.client (some client)).2 hcl
        rw [hc] at hsome; simp at hsome
  | some client =>
      have hcl := (portOwnerComponent_eq_iff A k.client (some client)).1 hc
      cases hs : portOwnerComponent A k.server with
      | none =>
          have hsNone := (portOwnerComponent_eq_iff A k.server none).1 hs
          constructor
          · intro h; simp [hc, hs] at h
          · rintro ⟨c0, s0, hcl0, hsr0, z1, z2, hz1', hz2', hne⟩
            have hsome := (portOwnerComponent_eq_iff A k.server (some s0)).2 hsr0
            rw [hs] at hsome; simp at hsome
      | some server =>
          have hsr := (portOwnerComponent_eq_iff A k.server (some server)).1 hs
          cases hz1 : zoneOfComponent A client with
          | none =>
              have hzNone := (zoneOfComponent_eq_iff A client none).1 hz1
              constructor
              · intro h; simp [hc, hs, hz1] at h
              · rintro ⟨c0, s0, hcl0, hsr0, zz1, zz2, hz1', hz2', hne⟩
                have hcEq : c0 = client := portOwnerSomeUnique hcl0 hcl
                have hsome := (zoneOfComponent_eq_iff A c0 (some zz1)).2 hz1'
                rw [hcEq] at hsome
                rw [hz1] at hsome; simp at hsome
          | some z1 =>
              have hz1spec := (zoneOfComponent_eq_iff A client (some z1)).1 hz1
              cases hz2 : zoneOfComponent A server with
              | none =>
                  have hzNone := (zoneOfComponent_eq_iff A server none).1 hz2
                  constructor
                  · intro h; simp [hc, hs, hz1, hz2] at h
                  · rintro ⟨c0, s0, hcl0, hsr0, zz1, zz2, hz1', hz2', hne⟩
                    have hsEq : s0 = server := portOwnerSomeUnique hsr0 hsr
                    have hsome := (zoneOfComponent_eq_iff A s0 (some zz2)).2 hz2'
                    rw [hsEq] at hsome
                    rw [hz2] at hsome; simp at hsome
              | some z2 =>
                  have hz2spec := (zoneOfComponent_eq_iff A server (some z2)).1 hz2
                  constructor
                  · intro h
                    simp only [hc, hs, hz1, hz2, beq_iff_eq] at h
                    exact ⟨client, server, hcl, hsr, z1, z2, hz1spec, hz2spec, by simpa [beq_iff_eq] using h⟩
                  · rintro ⟨c, s, hcl', hsr', z1', z2', hz1', hz2', hne⟩
                    have hcEq : c = client := portOwnerSomeUnique hcl' hcl
                    have hsEq : s = server := portOwnerSomeUnique hsr' hsr
                    subst hcEq; subst hsEq
                    have h1 : z1' = z1 := zoneOfComponent_some_unique hz1' hz1spec
                    have h2 : z2' = z2 := zoneOfComponent_some_unique hz2' hz2spec
                    subst h1; subst h2
                    simpa [hc, hs, hz1, hz2, beq_iff_eq] using hne

theorem gatewayApproved_eq_true_iff (A : Architecture) (connector : Id) :
    gatewayApproved A connector = true ↔ GatewayApprovedSpec A connector := by
  unfold gatewayApproved GatewayApprovedSpec
  rw [List.any_eq_true]
  constructor
  · rintro ⟨g, hg, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hgc, hga⟩, hmatch⟩
    cases ha : g.approver with
    | none => simp [ha] at hmatch
    | some approver =>
        cases he : g.expiresAt with
        | none => simp [ha, he] at hmatch
        | some expiry =>
            simp only [ha, he, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hmatch
            exact ⟨g, hg, hgc, hga, approver, expiry, ha, he,
              hmatch.1, by simpa using hmatch.2⟩
  · rintro ⟨g, hg, hgc, hga, approver, expiry, ha, he, hprin, hexp⟩
    refine ⟨g, hg, ?_⟩
    have hp : (A.principals.any (fun p => p.id == approver)) = true := by
      rw [List.any_eq_true]
      rcases hprin with ⟨p, hp, hpid⟩
      exact ⟨p, hp, by simpa [beq_iff_eq] using hpid⟩
    simp [hgc, hga, ha, he, hp, hexp]

theorem trustLevelSomeUnique {A : Architecture} {c : Id} {t1 t2 : Nat}
    (h1 : TrustLevelOfComponentSpec A c (some t1))
    (h2 : TrustLevelOfComponentSpec A c (some t2)) : t1 = t2 := by
  rcases h1 with ⟨z1, hz1, l1⟩
  rcases h2 with ⟨z2, hz2, l2⟩
  have hzEq := zoneOfComponent_some_unique hz1 hz2
  subst hzEq
  rcases l1 with ⟨tz1, f1, v1⟩
  rcases l2 with ⟨tz2, f2, v2⟩
  have htz := firstWhere_unique f1 f2
  rw [← v1, ← v2, htz]

theorem connectorTrustDowngrade_eq_true_iff (A : Architecture) (k : Connector) :
    connectorTrustDowngrade A k = true ↔ ConnectorDowngradeSpec A k := by
  unfold connectorTrustDowngrade ConnectorDowngradeSpec ConnectorClientSpec ConnectorServerSpec
  unfold connectorClientComponent connectorServerComponent
  cases hc : portOwnerComponent A k.client with
  | none =>
      have hcNone := (portOwnerComponent_eq_iff A k.client none).1 hc
      constructor
      · intro h; simp [hc] at h
      · rintro ⟨c0, s0, hcl, hsr, tc, ts, htc, hts, hgt⟩
        have hsome := (portOwnerComponent_eq_iff A k.client (some c0)).2 hcl
        rw [hc] at hsome; simp at hsome
  | some client =>
      have hcl := (portOwnerComponent_eq_iff A k.client (some client)).1 hc
      cases hs : portOwnerComponent A k.server with
      | none =>
          have hsNone := (portOwnerComponent_eq_iff A k.server none).1 hs
          constructor
          · intro h; simp [hc, hs] at h
          · rintro ⟨c0, s0, hcl0, hsr0, tc, ts, htc, hts, hgt⟩
            have hsome := (portOwnerComponent_eq_iff A k.server (some s0)).2 hsr0
            rw [hs] at hsome; simp at hsome
      | some server =>
          have hsr := (portOwnerComponent_eq_iff A k.server (some server)).1 hs
          cases htc : trustLevelOfComponent A client with
          | none =>
              have htcNone := (trustLevelOfComponent_eq_iff A client none).1 htc
              constructor
              · intro h; simp [hc, hs, htc] at h
              · rintro ⟨c0, s0, hcl0, hsr0, tc, ts, htc0, hts0, hgt⟩
                have hcEq : c0 = client := portOwnerSomeUnique hcl0 hcl
                rw [hcEq] at htc0
                have hsome := (trustLevelOfComponent_eq_iff A client (some tc)).2 htc0
                rw [htc] at hsome; simp at hsome
          | some tc =>
              have htcs := (trustLevelOfComponent_eq_iff A client (some tc)).1 htc
              cases hts : trustLevelOfComponent A server with
              | none =>
                  have htsNone := (trustLevelOfComponent_eq_iff A server none).1 hts
                  constructor
                  · intro h; simp [hc, hs, htc, hts] at h
                  · rintro ⟨c0, s0, hcl0, hsr0, tc0, ts0, htc0, hts0, hgt⟩
                    have hsEq : s0 = server := portOwnerSomeUnique hsr0 hsr
                    rw [hsEq] at hts0
                    have hsome := (trustLevelOfComponent_eq_iff A server (some ts0)).2 hts0
                    rw [hts] at hsome; simp at hsome
              | some ts =>
                  have htss := (trustLevelOfComponent_eq_iff A server (some ts)).1 hts
                  constructor
                  · intro h
                    simp only [hc, hs, htc, hts] at h
                    exact ⟨client, server, hcl, hsr, tc, ts, htcs, htss, by simpa using h⟩
                  · rintro ⟨c0, s0, hcl0, hsr0, tc0, ts0, htc0, hts0, hgt⟩
                    have hcEq : c0 = client := portOwnerSomeUnique hcl0 hcl
                    have hsEq : s0 = server := portOwnerSomeUnique hsr0 hsr
                    rw [hcEq] at htc0
                    rw [hsEq] at hts0
                    have e1 : tc0 = tc := trustLevelSomeUnique htc0 htcs
                    have e2 : ts0 = ts := trustLevelSomeUnique hts0 htss
                    rw [e1, e2] at hgt
                    simp only [hc, hs, htc, hts]
                    simpa using hgt

theorem unauthorizedCondition_iff (A : Architecture) (k : Connector) :
    (connectorIsCrossZone A k &&
      (!gatewayApproved A k.id || connectorTrustDowngrade A k)) = true ↔
      ConnectorCrossZoneSpec A k ∧
        (¬ GatewayApprovedSpec A k.id ∨ ConnectorDowngradeSpec A k) := by
  rw [Bool.and_eq_true, connectorIsCrossZone_eq_true_iff,
    Bool.or_eq_true, connectorTrustDowngrade_eq_true_iff]
  constructor
  · rintro ⟨hcross, hrest⟩
    refine ⟨hcross, ?_⟩
    rcases hrest with hgw | hdown
    · left
      intro hg
      have htrue : gatewayApproved A k.id = true :=
        (gatewayApproved_eq_true_iff A k.id).2 hg
      rw [htrue] at hgw
      simp at hgw
    · exact Or.inr hdown
  · rintro ⟨hcross, hrest⟩
    refine ⟨hcross, ?_⟩
    rcases hrest with hnot | hdown
    · left
      cases hg : gatewayApproved A k.id with
      | false => rfl
      | true => exact absurd ((gatewayApproved_eq_true_iff A k.id).1 hg) hnot
    · exact Or.inr hdown

theorem mem_unauthorizedCrossZoneConnectors_iff (A : Architecture) (cid : Id) :
    cid ∈ unauthorizedCrossZoneConnectors A ↔ UnauthorizedCrossZoneSpec A cid := by
  unfold unauthorizedCrossZoneConnectors UnauthorizedCrossZoneSpec
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_filter] at hk
    exact ⟨k, hk.1, rfl, (unauthorizedCondition_iff A k).1 hk.2⟩
  · rintro ⟨k, hk, rfl, hcond⟩
    exact ⟨k, by rw [List.mem_filter]; exact ⟨hk, (unauthorizedCondition_iff A k).2 hcond⟩, rfl⟩

theorem securityPolicyOk_eq_true_iff (A : Architecture) :
    securityPolicyOk A = true ↔ SecurityPolicyOkSpec A := by
  unfold securityPolicyOk SecurityPolicyOkSpec
  rw [Bool.and_eq_true]
  simp only [beq_iff_eq]
  constructor
  · intro h
    constructor
    · intro v hv
      exact (List.eq_nil_iff_forall_not_mem.1 h.1) v ((mem_dataAccessViolations_iff A v).2 hv)
    · intro cid hc
      exact (List.eq_nil_iff_forall_not_mem.1 h.2) cid
        ((mem_unauthorizedCrossZoneConnectors_iff A cid).2 hc)
  · intro h
    constructor
    · apply List.eq_nil_iff_forall_not_mem.2
      intro v hv
      exact h.1 v ((mem_dataAccessViolations_iff A v).1 hv)
    · apply List.eq_nil_iff_forall_not_mem.2
      intro cid hc
      exact h.2 cid ((mem_unauthorizedCrossZoneConnectors_iff A cid).1 hc)

end Architecture.SecurityProof
