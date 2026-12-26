import Architecture.Semantics.Conformance
import Architecture.Specs.Contracts

namespace Architecture

/-- Independent specification of a conformance issue: an extracted fact that
is absent from (or, for contracts, drifts from) the specification. -/
def ConformanceIssueSpec (spec extracted : Architecture) :
    ConformanceIssue → Prop
  | .undeclaredComponent component =>
      component ∈ extracted.components ∧ component ∉ spec.components
  | .undeclaredModuleDependency source target =>
      ∃ d ∈ extracted.moduleDependencies, d.source = source ∧
        d.target = target ∧ d ∉ spec.moduleDependencies
  | .undeclaredStoreWrite writer store =>
      ∃ w ∈ extracted.writes, w.writer = writer ∧ w.store = store ∧
        w ∉ spec.writes
  | .undeclaredStoreRead reader store =>
      ∃ r ∈ extracted.reads, r.reader = reader ∧ r.store = store ∧
        r ∉ spec.reads
  | .undeclaredPort port owner =>
      ∃ p ∈ extracted.ports, p.id = port ∧ p.owner = owner ∧
        ¬ ∃ sp ∈ spec.ports, sp.id = p.id ∧ sp.owner = p.owner ∧
          sp.direction = p.direction
  | .contractVersionDrift port expectedName actualName expectedMajor
      expectedMinor actualMajor actualMinor =>
      ∃ ec ∈ extracted.portContracts, ec.port = port ∧
        ec.name = actualName ∧ ec.major = actualMajor ∧
        ec.minor = actualMinor ∧
        ∃ sc, FirstPortContract spec ec.port sc ∧
          sc.name = expectedName ∧ sc.major = expectedMajor ∧
          sc.minor = expectedMinor ∧
          ¬ (ContractCompatibleSpec sc ec ∧ sc.name = ec.name ∧
            sc.major = ec.major ∧ sc.minor = ec.minor)

/-- Independent specification of conformance: no issue holds. -/
def ConformsSpec (spec extracted : Architecture) : Prop :=
  ∀ issue, ¬ ConformanceIssueSpec spec extracted issue

/-- Membership in the contract-drift component of `conformanceIssues`. -/
theorem mem_contractDriftIssues_iff (spec extracted : Architecture)
    (issue : ConformanceIssue) :
    issue ∈ extracted.portContracts.filterMap (fun ec =>
      match portContractFor spec ec.port with
      | none => none
      | some sc =>
          if contractsCompatible sc ec && sc.name == ec.name &&
              sc.major == ec.major && sc.minor == ec.minor then none
          else some (.contractVersionDrift ec.port sc.name ec.name sc.major
            sc.minor ec.major ec.minor)) ↔
      ∃ ec ∈ extracted.portContracts, ∃ sc,
        FirstPortContract spec ec.port sc ∧
        ¬ (ContractCompatibleSpec sc ec ∧ sc.name = ec.name ∧
          sc.major = ec.major ∧ sc.minor = ec.minor) ∧
        issue = .contractVersionDrift ec.port sc.name ec.name sc.major
          sc.minor ec.major ec.minor := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨ec, hec, hmatch⟩
    cases hsc : portContractFor spec ec.port with
    | none => simp [hsc] at hmatch
    | some sc =>
        by_cases hcond : (contractsCompatible sc ec && sc.name == ec.name &&
            sc.major == ec.major && sc.minor == ec.minor) = true
        · simp [hsc, hcond] at hmatch
        · have hfalse : (contractsCompatible sc ec && sc.name == ec.name &&
                sc.major == ec.major && sc.minor == ec.minor) = false := by
            cases hb : contractsCompatible sc ec && sc.name == ec.name &&
                sc.major == ec.major && sc.minor == ec.minor with
            | false => rfl
            | true => exact absurd hb hcond
          simp [hsc, hfalse] at hmatch
          refine ⟨ec, hec, sc,
            (portContractFor_eq_some_iff spec ec.port sc).1 hsc, ?_, hmatch.symm⟩
          rintro ⟨hcompat, hnameEq, hmajorEq, hminorEq⟩
          have htrue : (contractsCompatible sc ec && sc.name == ec.name &&
              sc.major == ec.major && sc.minor == ec.minor) = true := by
            simp [(contractsCompatible_eq_true_iff sc ec).2 hcompat,
              hnameEq, hmajorEq, hminorEq]
          rw [hfalse] at htrue
          simp at htrue
  · rintro ⟨ec, hec, sc, hfirst, hnot, rfl⟩
    refine ⟨ec, hec, ?_⟩
    have hsc : portContractFor spec ec.port = some sc :=
      (portContractFor_eq_some_iff spec ec.port sc).2 hfirst
    have hfalse : (contractsCompatible sc ec && sc.name == ec.name &&
        sc.major == ec.major && sc.minor == ec.minor) = false := by
      cases hb : contractsCompatible sc ec && sc.name == ec.name &&
          sc.major == ec.major && sc.minor == ec.minor with
      | false => rfl
      | true =>
          exfalso
          apply hnot
          simp only [Bool.and_eq_true, beq_iff_eq] at hb
          exact ⟨(contractsCompatible_eq_true_iff sc ec).1 hb.1.1.1,
            hb.1.1.2, hb.1.2, hb.2⟩
    simp [hsc, hfalse]

theorem mem_conformanceIssues_iff (spec extracted : Architecture)
    (issue : ConformanceIssue) :
    issue ∈ conformanceIssues spec extracted ↔
      ConformanceIssueSpec spec extracted issue := by
  cases issue with
  | undeclaredComponent component =>
      simp only [conformanceIssues, ConformanceIssueSpec, List.mem_append,
        List.mem_map, List.mem_filter]
      simp only [List.mem_filterMap]
      grind
  | undeclaredModuleDependency source target =>
      simp only [conformanceIssues, ConformanceIssueSpec, List.mem_append,
        List.mem_map, List.mem_filter]
      grind
  | undeclaredStoreWrite writer store =>
      simp only [conformanceIssues, ConformanceIssueSpec, List.mem_append,
        List.mem_map, List.mem_filter]
      grind
  | undeclaredStoreRead reader store =>
      simp only [conformanceIssues, ConformanceIssueSpec, List.mem_append,
        List.mem_map, List.mem_filter]
      grind
  | undeclaredPort port owner =>
      simp only [conformanceIssues, ConformanceIssueSpec, List.mem_append,
        List.mem_map, List.mem_filter]
      grind
  | contractVersionDrift port expectedName actualName expectedMajor
      expectedMinor actualMajor actualMinor =>
      simp only [conformanceIssues, ConformanceIssueSpec, List.mem_append,
        List.mem_map, List.mem_filter]
      have hc := mem_contractDriftIssues_iff spec extracted
        (.contractVersionDrift port expectedName actualName expectedMajor
          expectedMinor actualMajor actualMinor)
      grind

theorem conforms_eq_true_iff (spec extracted : Architecture) :
    conforms spec extracted = true ↔ ConformsSpec spec extracted := by
  unfold conforms ConformsSpec
  constructor
  · intro h issue hspec
    have hmem : issue ∈ conformanceIssues spec extracted :=
      (mem_conformanceIssues_iff spec extracted issue).2 hspec
    have hnil : conformanceIssues spec extracted = [] := by
      simpa using h
    rw [hnil] at hmem
    simp at hmem
  · intro h
    have hnil : conformanceIssues spec extracted = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro issue hmem
      exact h issue ((mem_conformanceIssues_iff spec extracted issue).1 hmem)
    simp [hnil]

/-- Meta-theorem: conformance preserves write sovereignty. If `spec`
satisfies data sovereignty and `extracted` conforms to `spec`, then every
extracted write is a declared specification write by the store's sole owner. -/
theorem conforms_preserves_write_sovereignty {spec extracted : Architecture}
    (hSpec : Holds .dataSovereignty spec)
    (hConf : conforms spec extracted = true) :
    ∀ w ∈ extracted.writes, w ∈ spec.writes ∧
      findOwner spec.storeOwners w.store = some w.writer := by
  intro w hw
  have hspec : ConformsSpec spec extracted :=
    (conforms_eq_true_iff spec extracted).1 hConf
  have hwSpec : w ∈ spec.writes := by
    by_cases hnot : w ∈ spec.writes
    · exact hnot
    · exfalso
      exact hspec (.undeclaredStoreWrite w.writer w.store)
        ⟨w, hw, rfl, rfl, hnot⟩
  refine ⟨hwSpec, ?_⟩
  have hdata : dataSovereignty spec = true := hSpec
  simp only [dataSovereignty, Bool.and_eq_true, List.all_eq_true] at hdata
  have hwrite := hdata.1.2 w hwSpec
  have howner := hwrite.2
  cases hfind : findOwner spec.storeOwners w.store with
  | none => simp [hfind] at howner
  | some owner =>
      simp [hfind, beq_iff_eq] at howner
      rw [howner]

end Architecture
