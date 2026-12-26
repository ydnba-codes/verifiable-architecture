import Architecture.Semantics.Refinement
import Architecture.Specs.Contracts

namespace Architecture

/-- Relational specification of `lookupMapping`: the result is `some a` when
the first matching mapping has abstract identifier `a`, and `none` when no
mapping matches. -/
def LookupMappingSpec (ms : List IdMapping) (c : Id) : Option Id → Prop
  | some a =>
      ∃ x : IdMapping,
        FirstWhere (fun y : IdMapping => y.concrete = c) ms x ∧ x.abstract = a
  | none =>
      FirstMatch (fun y : IdMapping => y.concrete = c) ms none

theorem lookupMapping_eq_iff (ms : List IdMapping) (c : Id) (o : Option Id) :
    lookupMapping ms c = o ↔ LookupMappingSpec ms c o := by
  unfold lookupMapping LookupMappingSpec
  cases o with
  | none =>
      rw [Option.map_eq_none_iff, find?_eq_none_iff_firstMatch]
      simp [FirstMatch, beq_iff_eq]
  | some a =>
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hfw := (find?_eq_some_iff_firstWhere
          (p := fun y : IdMapping => y.concrete == c)
          (l := ms) (a := x)).1 hx
        exact ⟨x, by simpa [beq_iff_eq] using hfw, rfl⟩
      · rintro ⟨x, hfw, rfl⟩
        refine ⟨x, ?_, rfl⟩
        exact (find?_eq_some_iff_firstWhere
          (p := fun y : IdMapping => y.concrete == c)
          (l := ms) (a := x)).2
          (by simpa [beq_iff_eq] using hfw)

/-- Relational specification of a refinement issue. -/
def RefinementIssueSpec (concrete abstract : Architecture) (m : RefinementMap) :
    RefinementIssue → Prop
  | .unmappedComponent c =>
      (c ∈ concrete.components ∨ ∃ w ∈ concrete.writes, w.writer = c) ∧
        lookupMapping m.componentMap c = none
  | .unknownAbstractComponent c a =>
      c ∈ concrete.components ∧
        lookupMapping m.componentMap c = some a ∧ a ∉ abstract.components
  | .unmappedStore s =>
      ((∃ st ∈ concrete.stores, st.id = s) ∨
          ∃ w ∈ concrete.writes, w.store = s) ∧
        lookupMapping m.storeMap s = none
  | .unknownAbstractStore s a =>
      (∃ st ∈ concrete.stores, st.id = s) ∧
        lookupMapping m.storeMap s = some a ∧
        ¬ ∃ st ∈ abstract.stores, st.id = a
  | .writeSovereigntyBroken cw cs aw as_ =>
      (∃ w ∈ concrete.writes, w.writer = cw ∧ w.store = cs) ∧
        lookupMapping m.componentMap cw = some aw ∧
        lookupMapping m.storeMap cs = some as_ ∧
        findOwner abstract.storeOwners as_ ≠ some aw
  | .unmappedUnit u =>
      u ∈ concrete.deploymentUnits ∧ lookupMapping m.unitMap u = none
  | .unknownAbstractUnit u a =>
      u ∈ concrete.deploymentUnits ∧
        lookupMapping m.unitMap u = some a ∧ a ∉ abstract.deploymentUnits
  | .unreflectedPlacement cc cu =>
      (∃ p ∈ concrete.placements, p.component = cc ∧ p.unit = cu) ∧
        ∃ ac au, lookupMapping m.componentMap cc = some ac ∧
          lookupMapping m.unitMap cu = some au ∧
          ¬ ∃ q ∈ abstract.placements, q.component = ac ∧ q.unit = au

/-- Refinement holds exactly when no refinement issue is specified. -/
def RefinesSpec (concrete abstract : Architecture) (m : RefinementMap) : Prop :=
  ∀ issue, ¬ RefinementIssueSpec concrete abstract m issue

/-- Relational specification of a migration-safety issue. -/
def MigrationSafetyIssueSpec (before after : Architecture) :
    MigrationSafetyIssue → Prop
  | .beforeNotWellFormed => ¬ WellFormed before
  | .afterNotWellFormed => ¬ WellFormed after
  | .breakingPortRemoval port =>
      (∃ p ∈ before.ports, p.id = port ∧ p.direction = .provided) ∧
        (∃ k ∈ after.connectors, k.server = port) ∧
        ¬ ∃ q ∈ after.ports, q.id = port ∧ q.direction = .provided
  | .breakingContractChange port =>
      (∃ p ∈ before.ports, p.id = port ∧ p.direction = .provided) ∧
        ∃ cBefore cAfter, FirstPortContract before port cBefore ∧
          FirstPortContract after port cAfter ∧
          ¬ ContractCompatibleSpec cBefore cAfter
  | .unmigratedStoreOwnerChange store oldOwner newOwner =>
      (∃ st ∈ before.stores, st.id = store) ∧
        (∃ st ∈ after.stores, st.id = store) ∧
        findOwner before.storeOwners store = some oldOwner ∧
        findOwner after.storeOwners store = some newOwner ∧
        oldOwner ≠ newOwner ∧
        ¬ ∃ mig ∈ after.migrations, mig.fromComponent = oldOwner ∧
          mig.toComponent = newOwner ∧
          (mig.status = .inProgress ∨ mig.status = .complete)

/-- A migration step is safe exactly when no migration-safety issue is
specified. -/
def SafeMigrationStepSpec (before after : Architecture) : Prop :=
  ∀ issue, ¬ MigrationSafetyIssueSpec before after issue

/-- A migration plan is safe when its singleton architecture is well-formed
and every consecutive step is safe. -/
def SafeMigrationPlanSpec : List Architecture → Prop
  | [] => True
  | [A] => WellFormed A
  | A :: B :: rest => SafeMigrationStepSpec A B ∧ SafeMigrationPlanSpec (B :: rest)

theorem mem_componentMappingIssues_iff (abstract : Architecture)
    (m : RefinementMap) (c : Id) (issue : RefinementIssue) :
    issue ∈ componentMappingIssues abstract m c ↔
      (issue = .unmappedComponent c ∧
          lookupMapping m.componentMap c = none) ∨
        ∃ a, issue = .unknownAbstractComponent c a ∧
          lookupMapping m.componentMap c = some a ∧
          a ∉ abstract.components := by
  unfold componentMappingIssues
  cases h : lookupMapping m.componentMap c with
  | none => simp
  | some a =>
      by_cases ha : a ∈ abstract.components
      · have hc : abstract.components.contains a = true :=
          List.contains_iff_mem.2 ha
        simp_all <;> grind
      · have hc : abstract.components.contains a = false := by
          cases hb : abstract.components.contains a with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.1 hb) ha
        simp_all <;> grind

theorem mem_storeMappingIssues_iff (abstract : Architecture)
    (m : RefinementMap) (s : Id) (issue : RefinementIssue) :
    issue ∈ storeMappingIssues abstract m s ↔
      (issue = .unmappedStore s ∧ lookupMapping m.storeMap s = none) ∨
        ∃ a, issue = .unknownAbstractStore s a ∧
          lookupMapping m.storeMap s = some a ∧
          ¬ ∃ st ∈ abstract.stores, st.id = a := by
  unfold storeMappingIssues
  cases h : lookupMapping m.storeMap s with
  | none => simp
  | some a =>
      by_cases ha : ∃ st ∈ abstract.stores, st.id = a
      · have hc : abstract.stores.any (fun t => t.id == a) = true := by
          rw [List.any_eq_true]
          rcases ha with ⟨st, hst, rfl⟩
          exact ⟨st, hst, by simp⟩
        simp_all <;> grind
      · have hc : abstract.stores.any (fun t => t.id == a) = false := by
          cases hb : abstract.stores.any (fun t => t.id == a) with
          | false => rfl
          | true =>
              rw [List.any_eq_true] at hb
              rcases hb with ⟨st, hst, hid⟩
              exact absurd ⟨st, hst, by simpa using hid⟩ ha
        simp_all <;> grind

theorem mem_writeRefinementIssues_iff (abstract : Architecture)
    (m : RefinementMap) (w : WriteAccess) (issue : RefinementIssue) :
    issue ∈ writeRefinementIssues abstract m w ↔
      (issue = .unmappedComponent w.writer ∧
          lookupMapping m.componentMap w.writer = none) ∨
        (issue = .unmappedStore w.store ∧
          lookupMapping m.storeMap w.store = none) ∨
        ∃ aw as_, issue = .writeSovereigntyBroken w.writer w.store aw as_ ∧
          lookupMapping m.componentMap w.writer = some aw ∧
          lookupMapping m.storeMap w.store = some as_ ∧
          findOwner abstract.storeOwners as_ ≠ some aw := by
  unfold writeRefinementIssues
  cases hc : lookupMapping m.componentMap w.writer with
  | none =>
      cases hs : lookupMapping m.storeMap w.store with
      | none => simp
      | some as_ => simp
  | some aw =>
      cases hs : lookupMapping m.storeMap w.store with
      | none => simp
      | some as_ =>
          by_cases ho : findOwner abstract.storeOwners as_ = some aw
          · simp_all <;> grind
          · simp_all <;> grind

theorem mem_unitMappingIssues_iff (abstract : Architecture)
    (m : RefinementMap) (u : Id) (issue : RefinementIssue) :
    issue ∈ unitMappingIssues abstract m u ↔
      (issue = .unmappedUnit u ∧ lookupMapping m.unitMap u = none) ∨
        ∃ a, issue = .unknownAbstractUnit u a ∧
          lookupMapping m.unitMap u = some a ∧
          a ∉ abstract.deploymentUnits := by
  unfold unitMappingIssues
  cases h : lookupMapping m.unitMap u with
  | none => simp
  | some a =>
      by_cases ha : a ∈ abstract.deploymentUnits
      · have hc : abstract.deploymentUnits.contains a = true :=
          List.contains_iff_mem.2 ha
        simp_all <;> grind
      · have hc : abstract.deploymentUnits.contains a = false := by
          cases hb : abstract.deploymentUnits.contains a with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.1 hb) ha
        simp_all <;> grind

theorem mem_placementRefinementIssues_iff (abstract : Architecture)
    (m : RefinementMap) (p : Placement) (issue : RefinementIssue) :
    issue ∈ placementRefinementIssues abstract m p ↔
      ∃ ac au, issue = .unreflectedPlacement p.component p.unit ∧
        lookupMapping m.componentMap p.component = some ac ∧
        lookupMapping m.unitMap p.unit = some au ∧
        ¬ ∃ q ∈ abstract.placements, q.component = ac ∧ q.unit = au := by
  unfold placementRefinementIssues
  cases hc : lookupMapping m.componentMap p.component with
  | none =>
      cases hu : lookupMapping m.unitMap p.unit with
      | none => simp
      | some au => simp
  | some ac =>
      cases hu : lookupMapping m.unitMap p.unit with
      | none => simp
      | some au =>
          by_cases hq : ∃ q ∈ abstract.placements,
              q.component = ac ∧ q.unit = au
          · have hb : abstract.placements.any
                  (fun q => q.component == ac && q.unit == au) = true := by
              rw [List.any_eq_true]
              rcases hq with ⟨q, hq, hcomp, hunit⟩
              exact ⟨q, hq, by simp [hcomp, hunit]⟩
            simp_all <;> grind
          · have hb : abstract.placements.any
                  (fun q => q.component == ac && q.unit == au) = false := by
              cases hb : abstract.placements.any
                    (fun q => q.component == ac && q.unit == au) with
              | false => rfl
              | true =>
                  rw [List.any_eq_true] at hb
                  rcases hb with ⟨q, hqmem, hcond⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  exact absurd ⟨q, hqmem, hcond.1, hcond.2⟩ hq
            simp_all <;> grind

theorem mem_refinementIssues_iff (concrete abstract : Architecture)
    (m : RefinementMap) (issue : RefinementIssue) :
    issue ∈ refinementIssues concrete abstract m ↔
      RefinementIssueSpec concrete abstract m issue := by
  cases issue with
  | unmappedComponent c =>
      simp [refinementIssues, RefinementIssueSpec,
        mem_componentMappingIssues_iff, mem_storeMappingIssues_iff,
        mem_writeRefinementIssues_iff, mem_unitMappingIssues_iff,
        mem_placementRefinementIssues_iff] <;> grind
  | unknownAbstractComponent c a =>
      simp [refinementIssues, RefinementIssueSpec,
        mem_componentMappingIssues_iff, mem_storeMappingIssues_iff,
        mem_writeRefinementIssues_iff, mem_unitMappingIssues_iff,
        mem_placementRefinementIssues_iff] <;> grind
  | unmappedStore s =>
      simp [refinementIssues, RefinementIssueSpec,
        mem_componentMappingIssues_iff, mem_storeMappingIssues_iff,
        mem_writeRefinementIssues_iff, mem_unitMappingIssues_iff,
        mem_placementRefinementIssues_iff] <;> grind
  | unknownAbstractStore s a =>
      simp [refinementIssues, RefinementIssueSpec,
        mem_componentMappingIssues_iff, mem_storeMappingIssues_iff,
        mem_writeRefinementIssues_iff, mem_unitMappingIssues_iff,
        mem_placementRefinementIssues_iff] <;> grind
  | writeSovereigntyBroken cw cs aw as_ =>
      simp [refinementIssues, RefinementIssueSpec,
        mem_componentMappingIssues_iff, mem_storeMappingIssues_iff,
        mem_writeRefinementIssues_iff, mem_unitMappingIssues_iff,
        mem_placementRefinementIssues_iff] <;> grind
  | unmappedUnit u =>
      simp [refinementIssues, RefinementIssueSpec,
        mem_componentMappingIssues_iff, mem_storeMappingIssues_iff,
        mem_writeRefinementIssues_iff, mem_unitMappingIssues_iff,
        mem_placementRefinementIssues_iff] <;> grind
  | unknownAbstractUnit u a =>
      simp [refinementIssues, RefinementIssueSpec,
        mem_componentMappingIssues_iff, mem_storeMappingIssues_iff,
        mem_writeRefinementIssues_iff, mem_unitMappingIssues_iff,
        mem_placementRefinementIssues_iff] <;> grind
  | unreflectedPlacement cc cu =>
      simp [refinementIssues, RefinementIssueSpec,
        mem_componentMappingIssues_iff, mem_storeMappingIssues_iff,
        mem_writeRefinementIssues_iff, mem_unitMappingIssues_iff,
        mem_placementRefinementIssues_iff] <;> grind

theorem refines_eq_true_iff (concrete abstract : Architecture)
    (m : RefinementMap) :
    refines concrete abstract m = true ↔
      RefinesSpec concrete abstract m := by
  unfold refines RefinesSpec
  simp only [beq_iff_eq]
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h issue hi
    exact h issue ((mem_refinementIssues_iff concrete abstract m issue).2 hi)
  · intro h issue hmem
    exact h issue ((mem_refinementIssues_iff concrete abstract m issue).1 hmem)

/-- Meta-theorem: refinement preserves write sovereignty. Every concrete
write maps to an abstract writer that owns the mapped abstract store. -/
theorem refines_preserves_write_sovereignty {concrete abstract : Architecture}
    {m : RefinementMap} (h : refines concrete abstract m = true)
    {w : WriteAccess} (hw : w ∈ concrete.writes) :
    ∃ aw as_, lookupMapping m.componentMap w.writer = some aw ∧
      lookupMapping m.storeMap w.store = some as_ ∧
      findOwner abstract.storeOwners as_ = some aw := by
  have hspec := (refines_eq_true_iff concrete abstract m).1 h
  cases hc : lookupMapping m.componentMap w.writer with
  | none =>
      exfalso
      exact hspec (.unmappedComponent w.writer)
        ⟨Or.inr ⟨w, hw, rfl⟩, hc⟩
  | some aw =>
      cases hs : lookupMapping m.storeMap w.store with
      | none =>
          exfalso
          exact hspec (.unmappedStore w.store)
            ⟨Or.inr ⟨w, hw, rfl⟩, hs⟩
      | some as_ =>
          by_cases ho : findOwner abstract.storeOwners as_ = some aw
          · exact ⟨aw, as_, rfl, rfl, ho⟩
          · exfalso
            exact hspec (.writeSovereigntyBroken w.writer w.store aw as_)
              ⟨⟨w, hw, rfl, rfl⟩, hc, hs, ho⟩

theorem portStillRequiredIn_eq_true_iff (after : Architecture) (port : Id) :
    portStillRequiredIn after port = true ↔
      ∃ k ∈ after.connectors, k.server = port := by
  simp [portStillRequiredIn, List.any_eq_true, beq_iff_eq] <;> grind

theorem mem_breakingPortRemovalIssues_iff (before after : Architecture)
    (issue : MigrationSafetyIssue) :
    issue ∈ breakingPortRemovalIssues before after ↔
      ∃ p ∈ before.ports, issue = .breakingPortRemoval p.id ∧
        p.direction = .provided ∧
        (∃ k ∈ after.connectors, k.server = p.id) ∧
        ¬ ∃ q ∈ after.ports, q.id = p.id ∧ q.direction = .provided := by
  unfold breakingPortRemovalIssues
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hmem⟩
    by_cases hdir : p.direction = .provided
    · by_cases hreq : ∃ k ∈ after.connectors, k.server = p.id
      · by_cases hrem : ∃ q ∈ after.ports,
            q.id = p.id ∧ q.direction = .provided
        · have hcond : (p.direction == .provided &&
              portStillRequiredIn after p.id &&
              !(after.ports.any
                (fun q => q.id == p.id && q.direction == .provided))) = false := by
            simp [hdir, hreq, portStillRequiredIn_eq_true_iff, hrem,
              List.any_eq_true, beq_iff_eq] <;> grind
          simp [hcond] at hmem
        · have hcond : (p.direction == .provided &&
              portStillRequiredIn after p.id &&
              !(after.ports.any
                (fun q => q.id == p.id && q.direction == .provided))) = true := by
            simp [hdir, hreq, portStillRequiredIn_eq_true_iff,
              beq_iff_eq] <;> grind
          simp [hcond] at hmem
          exact ⟨p, hp, hmem, hdir, hreq, hrem⟩
      · have hcond : (p.direction == .provided &&
            portStillRequiredIn after p.id &&
            !(after.ports.any
              (fun q => q.id == p.id && q.direction == .provided))) = false := by
          simp [hdir, portStillRequiredIn_eq_true_iff, hreq]
        simp [hcond] at hmem
    · have hcond : (p.direction == .provided &&
          portStillRequiredIn after p.id &&
          !(after.ports.any
            (fun q => q.id == p.id && q.direction == .provided))) = false := by
        simp [hdir]
      simp [hcond] at hmem
  · rintro ⟨p, hp, rfl, hdir, hreq, hrem⟩
    refine ⟨p, hp, ?_⟩
    have hcond : (p.direction == .provided &&
        portStillRequiredIn after p.id &&
        !(after.ports.any
          (fun q => q.id == p.id && q.direction == .provided))) = true := by
      simp [hdir, hreq, portStillRequiredIn_eq_true_iff,
        beq_iff_eq] <;> grind
    simp [hcond]

theorem mem_breakingContractChangeIssues_iff (before after : Architecture)
    (issue : MigrationSafetyIssue) :
    issue ∈ breakingContractChangeIssues before after ↔
      ∃ p ∈ before.ports, issue = .breakingContractChange p.id ∧
        p.direction = .provided ∧
        ∃ cBefore cAfter, FirstPortContract before p.id cBefore ∧
          FirstPortContract after p.id cAfter ∧
          ¬ ContractCompatibleSpec cBefore cAfter := by
  unfold breakingContractChangeIssues
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hmem⟩
    by_cases hdir : p.direction = .provided
    · have hdirb : (p.direction == .provided) = true := by simp [hdir]
      simp [hdirb] at hmem
      cases hb : portContractFor before p.id with
      | none => simp [hb] at hmem
      | some cBefore =>
          cases ha : portContractFor after p.id with
          | none => simp [hb, ha] at hmem
          | some cAfter =>
              by_cases hcomp : contractsCompatible cBefore cAfter = true
              · simp [hb, ha, hcomp] at hmem
              · have hcomp' : contractsCompatible cBefore cAfter = false := by
                  cases hc : contractsCompatible cBefore cAfter with
                  | false => rfl
                  | true => exact absurd hc hcomp
                simp [hb, ha, hcomp'] at hmem
                refine ⟨p, hp, hmem, hdir, cBefore, cAfter,
                  (portContractFor_eq_some_iff before p.id cBefore).1 hb,
                  (portContractFor_eq_some_iff after p.id cAfter).1 ha, ?_⟩
                intro hspec
                have htrue : contractsCompatible cBefore cAfter = true :=
                  (contractsCompatible_eq_true_iff _ _).2 hspec
                rw [hcomp'] at htrue
                simp at htrue
    · have hdirb : (p.direction == .provided) = false := by
        cases hb : p.direction == .provided with
        | false => rfl
        | true =>
            have : p.direction = .provided := by simpa using hb
            exact absurd this hdir
      simp [hdirb] at hmem
  · rintro ⟨p, hp, rfl, hdir, cBefore, cAfter, hbSpec, haSpec, hnot⟩
    refine ⟨p, hp, ?_⟩
    have hdirb : (p.direction == .provided) = true := by simp [hdir]
    have hb : portContractFor before p.id = some cBefore :=
      (portContractFor_eq_some_iff before p.id cBefore).2 hbSpec
    have ha : portContractFor after p.id = some cAfter :=
      (portContractFor_eq_some_iff after p.id cAfter).2 haSpec
    have hcomp : contractsCompatible cBefore cAfter = false := by
      cases hc : contractsCompatible cBefore cAfter with
      | false => rfl
      | true => exact absurd ((contractsCompatible_eq_true_iff _ _).1 hc) hnot
    simp [hdirb, hb, ha, hcomp]

theorem mem_unmigratedStoreOwnerIssues_iff (before after : Architecture)
    (issue : MigrationSafetyIssue) :
    issue ∈ unmigratedStoreOwnerIssues before after ↔
      ∃ s ∈ before.stores, ∃ o1 o2,
        issue = .unmigratedStoreOwnerChange s.id o1 o2 ∧
        (∃ t ∈ after.stores, t.id = s.id) ∧
        findOwner before.storeOwners s.id = some o1 ∧
        findOwner after.storeOwners s.id = some o2 ∧
        o1 ≠ o2 ∧
        ¬ ∃ mig ∈ after.migrations, mig.fromComponent = o1 ∧
          mig.toComponent = o2 ∧
          (mig.status = .inProgress ∨ mig.status = .complete) := by
  unfold unmigratedStoreOwnerIssues
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, hmem⟩
    by_cases hex : ∃ t ∈ after.stores, t.id = s.id
    · have hany : after.stores.any (fun t => t.id == s.id) = true := by
        rw [List.any_eq_true]
        rcases hex with ⟨t, ht, hid⟩
        exact ⟨t, ht, by simp [hid]⟩
      simp only [hany, ↓reduceIte] at hmem
      cases hb : findOwner before.storeOwners s.id with
      | none => simp [hb] at hmem
      | some o1 =>
          cases ha : findOwner after.storeOwners s.id with
          | none => simp [hb, ha] at hmem
          | some o2 =>
              by_cases hne : o1 = o2
              · subst hne
                simp [hb, ha] at hmem
              · have hneb : (o1 == o2) = false := by simp [hne]
                by_cases hmig : ∃ mig ∈ after.migrations,
                    mig.fromComponent = o1 ∧ mig.toComponent = o2 ∧
                      (mig.status = .inProgress ∨ mig.status = .complete)
                · have hmigb : after.migrations.any (fun mig =>
                      mig.fromComponent == o1 && mig.toComponent == o2 &&
                        (mig.status == .inProgress ||
                          mig.status == .complete)) = true := by
                    rw [List.any_eq_true]
                    rcases hmig with ⟨mig, hmig, h1, h2, h3⟩
                    refine ⟨mig, hmig, ?_⟩
                    rcases h3 with h3 | h3 <;> simp [h1, h2, h3]
                  simp [hb, ha, hneb, hmigb] at hmem
                · have hmigb : after.migrations.any (fun mig =>
                      mig.fromComponent == o1 && mig.toComponent == o2 &&
                        (mig.status == .inProgress ||
                          mig.status == .complete)) = false := by
                    cases hb2 : after.migrations.any (fun mig =>
                        mig.fromComponent == o1 && mig.toComponent == o2 &&
                          (mig.status == .inProgress ||
                            mig.status == .complete)) with
                    | false => rfl
                    | true =>
                        rw [List.any_eq_true] at hb2
                        rcases hb2 with ⟨mig, hm2, hcond⟩
                        simp only [Bool.and_eq_true, beq_iff_eq,
                          Bool.or_eq_true] at hcond
                        have hstat : mig.status = .inProgress ∨
                            mig.status = .complete := by
                          rcases hcond.2 with h | h
                          · exact Or.inl (by simpa using h)
                          · exact Or.inr (by simpa using h)
                        exact absurd ⟨mig, hm2, hcond.1.1, hcond.1.2, hstat⟩ hmig
                  simp [hb, ha, hneb, hmigb] at hmem
                  exact ⟨s, hs, o1, o2, hmem, hex, hb, ha, hne, hmig⟩
    · have hany : after.stores.any (fun t => t.id == s.id) = false := by
        cases hb : after.stores.any (fun t => t.id == s.id) with
        | false => rfl
        | true =>
            rw [List.any_eq_true] at hb
            rcases hb with ⟨t, ht, hid⟩
            exact absurd ⟨t, ht, by simpa using hid⟩ hex
      simp [hany] at hmem
  · rintro ⟨s, hs, o1, o2, rfl, hex, hb, ha, hne, hmig⟩
    refine ⟨s, hs, ?_⟩
    have hany : after.stores.any (fun t => t.id == s.id) = true := by
      rw [List.any_eq_true]
      rcases hex with ⟨t, ht, hid⟩
      exact ⟨t, ht, by simp [hid]⟩
    have hneb : (o1 == o2) = false := by simp [hne]
    have hmigb : after.migrations.any (fun mig =>
        mig.fromComponent == o1 && mig.toComponent == o2 &&
          (mig.status == .inProgress || mig.status == .complete)) = false := by
      cases hb2 : after.migrations.any (fun mig =>
          mig.fromComponent == o1 && mig.toComponent == o2 &&
            (mig.status == .inProgress || mig.status == .complete)) with
      | false => rfl
      | true =>
          rw [List.any_eq_true] at hb2
          rcases hb2 with ⟨mig, hm2, hcond⟩
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hcond
          have hstat : mig.status = .inProgress ∨ mig.status = .complete := by
            rcases hcond.2 with h | h
            · exact Or.inl (by simpa using h)
            · exact Or.inr (by simpa using h)
          exact absurd ⟨mig, hm2, hcond.1.1, hcond.1.2, hstat⟩ hmig
    simp [hany, hb, ha, hneb, hmigb]

theorem mem_safeMigrationStepIssues_iff (before after : Architecture)
    (issue : MigrationSafetyIssue) :
    issue ∈ safeMigrationStepIssues before after ↔
      MigrationSafetyIssueSpec before after issue := by
  cases issue with
  | beforeNotWellFormed =>
      unfold safeMigrationStepIssues MigrationSafetyIssueSpec
      cases hb : kernelOk before with
      | false =>
          cases ha : kernelOk after with
          | false =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
          | true =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
      | true =>
          cases ha : kernelOk after with
          | false =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
          | true =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
  | afterNotWellFormed =>
      unfold safeMigrationStepIssues MigrationSafetyIssueSpec
      cases hb : kernelOk before with
      | false =>
          cases ha : kernelOk after with
          | false =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
          | true =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
      | true =>
          cases ha : kernelOk after with
          | false =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
          | true =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
  | breakingPortRemoval port =>
      unfold safeMigrationStepIssues MigrationSafetyIssueSpec
      cases hb : kernelOk before with
      | false =>
          cases ha : kernelOk after with
          | false =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
          | true =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
      | true =>
          cases ha : kernelOk after with
          | false =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
          | true =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
  | breakingContractChange port =>
      unfold safeMigrationStepIssues MigrationSafetyIssueSpec
      cases hb : kernelOk before with
      | false =>
          cases ha : kernelOk after with
          | false =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
          | true =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
      | true =>
          cases ha : kernelOk after with
          | false =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
          | true =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
  | unmigratedStoreOwnerChange store oldOwner newOwner =>
      unfold safeMigrationStepIssues MigrationSafetyIssueSpec
      cases hb : kernelOk before with
      | false =>
          cases ha : kernelOk after with
          | false =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
          | true =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
      | true =>
          cases ha : kernelOk after with
          | false =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]
          | true =>
              simp_all [mem_breakingPortRemovalIssues_iff,
                mem_breakingContractChangeIssues_iff,
                mem_unmigratedStoreOwnerIssues_iff] <;> grind [kernelOk_eq_true_iff]

theorem safeMigrationStep_eq_true_iff (before after : Architecture) :
    safeMigrationStep before after = true ↔
      SafeMigrationStepSpec before after := by
  unfold safeMigrationStep SafeMigrationStepSpec
  simp only [beq_iff_eq]
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h issue hi
    exact h issue ((mem_safeMigrationStepIssues_iff before after issue).2 hi)
  · intro h issue hmem
    exact h issue ((mem_safeMigrationStepIssues_iff before after issue).1 hmem)

/-- Meta-theorem: every architecture in a safe migration plan is
well-formed. -/
theorem safeMigrationPlan_all_wellFormed {steps : List Architecture}
    (h : safeMigrationPlan steps = true) :
    ∀ A ∈ steps, WellFormed A := by
  induction steps with
  | nil =>
      intro A hA
      simp at hA
  | cons X rest ih =>
      intro A hA
      cases rest with
      | nil =>
          have hk : kernelOk X = true := by
            simpa [safeMigrationPlan] using h
          have hAX : A = X := by simpa using hA
          subst hAX
          exact (kernelOk_eq_true_iff A).1 hk
      | cons Y rest' =>
          have hboth : safeMigrationStep X Y = true ∧
              safeMigrationPlan (Y :: rest') = true := by
            have hh := h
            simp only [safeMigrationPlan, Bool.and_eq_true] at hh
            exact hh
          rcases List.mem_cons.1 hA with rfl | hA
          · have hspec := (safeMigrationStep_eq_true_iff A Y).1 hboth.1
            have hbefore := hspec .beforeNotWellFormed
            by_cases hX : WellFormed A
            · exact hX
            · exact absurd hX hbefore
          · exact ih hboth.2 A hA

end Architecture
