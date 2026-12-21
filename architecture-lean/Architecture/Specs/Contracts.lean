import Architecture.Semantics.Contracts
import Architecture.Specs.Common

namespace Architecture

def FirstPortContract (A : Architecture) (port : Id) (c : PortContract) : Prop :=
  FirstWhere (fun x : PortContract => x.port = port) A.portContracts c

def HasPortContract (A : Architecture) (port : Id) : Prop :=
  ∃ c, FirstPortContract A port c

def ContractCompatibleSpec (client server : PortContract) : Prop :=
  client.name = server.name ∧ client.major = server.major ∧
    client.minor ≤ server.minor

def MissingContractSpec (A : Architecture) (k : Connector) : Prop :=
  k ∈ A.connectors ∧
    (¬ HasPortContract A k.client ∨ ¬ HasPortContract A k.server)

def IncompatibleContractSpec (A : Architecture) (k : Connector) : Prop :=
  k ∈ A.connectors ∧
    ∃ client server,
      FirstPortContract A k.client client ∧
      FirstPortContract A k.server server ∧
      ¬ ContractCompatibleSpec client server

def ContractsOkSpec (A : Architecture) : Prop :=
  ∀ k ∈ A.connectors,
    HasPortContract A k.client ∧ HasPortContract A k.server ∧
      ∀ client server,
        FirstPortContract A k.client client →
        FirstPortContract A k.server server →
        ContractCompatibleSpec client server

theorem portContractFor_eq_some_iff (A : Architecture) (port : Id)
    (c : PortContract) :
    portContractFor A port = some c ↔ FirstPortContract A port c := by
  unfold portContractFor FirstPortContract
  have h := find?_eq_some_iff_firstWhere
    (p := fun x : PortContract => x.port == port) (l := A.portContracts) (a := c)
  simpa [beq_iff_eq] using h

theorem portContractFor_eq_none_iff (A : Architecture) (port : Id) :
    portContractFor A port = none ↔ ¬ HasPortContract A port := by
  unfold portContractFor HasPortContract FirstPortContract
  cases hfind : A.portContracts.find? (fun x : PortContract => x.port == port) with
  | none =>
      have hnone := (find?_eq_none_iff_firstMatch
        (p := fun x : PortContract => x.port == port) (l := A.portContracts)).1 hfind
      constructor
      · intro _ ⟨c, hc⟩
        have hcc : c ∈ A.portContracts := by
          rcases hc with ⟨_, pre, post, heq, _⟩
          rw [heq]; simp
        have hpc : (c.port == port) = true := by
          simpa [beq_iff_eq] using hc.1
        exact hnone c hcc hpc
      · intro _; rfl
  | some c =>
      have hsome := (find?_eq_some_iff_firstWhere
        (p := fun x : PortContract => x.port == port) (l := A.portContracts) (a := c)).1 hfind
      have hsome' : FirstWhere (fun x : PortContract => x.port = port) A.portContracts c := by
        simpa [beq_iff_eq] using hsome
      constructor
      · intro h; simp at h
      · intro h; exact absurd ⟨c, hsome'⟩ h

theorem contractsCompatible_eq_true_iff (client server : PortContract) :
    contractsCompatible client server = true ↔
      ContractCompatibleSpec client server := by
  unfold contractsCompatible ContractCompatibleSpec
  simp [beq_iff_eq, decide_eq_true_eq, and_assoc]

theorem missingContractCondition_iff (A : Architecture) (k : Connector) :
    ((portContractFor A k.client).isNone ||
      (portContractFor A k.server).isNone) = true ↔
      (¬ HasPortContract A k.client ∨ ¬ HasPortContract A k.server) := by
  simp [Bool.or_eq_true, Option.isNone_iff_eq_none, portContractFor_eq_none_iff]

theorem mem_missingContractConnectors_iff (A : Architecture) (cid : Id) :
    cid ∈ missingContractConnectors A ↔
      ∃ k ∈ A.connectors, k.id = cid ∧
        (¬ HasPortContract A k.client ∨ ¬ HasPortContract A k.server) := by
  unfold missingContractConnectors
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_filter] at hk
    exact ⟨k, hk.1, rfl, (missingContractCondition_iff A k).1 hk.2⟩
  · rintro ⟨k, hk, rfl, h⟩
    exact ⟨k, by rw [List.mem_filter]; exact ⟨hk, (missingContractCondition_iff A k).2 h⟩, rfl⟩

theorem incompatibleContractCondition_iff (A : Architecture) (k : Connector) :
    (match portContractFor A k.client, portContractFor A k.server with
     | some client, some server => !contractsCompatible client server
     | _, _ => false) = true ↔
      ∃ client server, FirstPortContract A k.client client ∧
        FirstPortContract A k.server server ∧
        ¬ ContractCompatibleSpec client server := by
  cases hc : portContractFor A k.client with
  | none =>
      have hnc := (portContractFor_eq_none_iff A k.client).1 hc
      constructor
      · intro h; simp at h
      · rintro ⟨client, server, hclient, hserver, h⟩
        exact absurd ⟨client, hclient⟩ hnc
  | some client =>
      have hclient := (portContractFor_eq_some_iff A k.client client).1 hc
      cases hs : portContractFor A k.server with
      | none =>
          have hns := (portContractFor_eq_none_iff A k.server).1 hs
          constructor
          · intro h; simp at h
          · rintro ⟨_, server, _, hserver, _⟩
            exact absurd ⟨server, hserver⟩ hns
      | some server =>
          have hserver := (portContractFor_eq_some_iff A k.server server).1 hs
          constructor
          · intro h
            simp at h
            have hnot : ¬ ContractCompatibleSpec client server := by
              intro hspec
              have htrue : contractsCompatible client server = true :=
                (contractsCompatible_eq_true_iff _ _).2 hspec
              rw [htrue] at h
              simp at h
            exact ⟨client, server, hclient, hserver, hnot⟩
          · rintro ⟨c, s, hc', hs', h⟩
            have hceq : c = client := firstWhere_unique hc' hclient
            have hseq : s = server := firstWhere_unique hs' hserver
            rw [hceq, hseq] at h
            have hfalse : contractsCompatible client server = false := by
              cases hb : contractsCompatible client server with
              | false => rfl
              | true => exact absurd ((contractsCompatible_eq_true_iff _ _).1 hb) h
            simp [hfalse]

theorem mem_incompatibleContractConnectors_iff (A : Architecture) (cid : Id) :
    cid ∈ incompatibleContractConnectors A ↔
      ∃ k ∈ A.connectors, k.id = cid ∧
        ∃ client server, FirstPortContract A k.client client ∧
          FirstPortContract A k.server server ∧
          ¬ ContractCompatibleSpec client server := by
  unfold incompatibleContractConnectors
  rw [List.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.mem_filter] at hk
    exact ⟨k, hk.1, rfl, (incompatibleContractCondition_iff A k).1 hk.2⟩
  · rintro ⟨k, hk, rfl, h⟩
    exact ⟨k, by rw [List.mem_filter]; exact ⟨hk, (incompatibleContractCondition_iff A k).2 h⟩, rfl⟩

theorem missingContractConnectors_nil_iff (A : Architecture) :
    missingContractConnectors A = [] ↔
      ∀ k ∈ A.connectors,
        HasPortContract A k.client ∧ HasPortContract A k.server := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h k hk
    constructor
    · by_cases hc : HasPortContract A k.client
      · exact hc
      · exact absurd ((mem_missingContractConnectors_iff A k.id).2
          ⟨k, hk, rfl, Or.inl hc⟩) (h k.id)
    · by_cases hs : HasPortContract A k.server
      · exact hs
      · exact absurd ((mem_missingContractConnectors_iff A k.id).2
          ⟨k, hk, rfl, Or.inr hs⟩) (h k.id)
  · intro h cid hmem
    rcases (mem_missingContractConnectors_iff A cid).1 hmem with
      ⟨k, hk, rfl, hmiss⟩
    exact hmiss.elim (fun hc => hc (h k hk).1) (fun hs => hs (h k hk).2)

theorem incompatibleContractConnectors_nil_iff (A : Architecture) :
    incompatibleContractConnectors A = [] ↔
      ∀ k ∈ A.connectors, ∀ client server : PortContract,
        FirstPortContract A k.client client →
        FirstPortContract A k.server server →
        ContractCompatibleSpec client server := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h k hk client server hclient hserver
    by_cases hspec : ContractCompatibleSpec client server
    · exact hspec
    · exact absurd ((mem_incompatibleContractConnectors_iff A k.id).2
        ⟨k, hk, rfl, client, server, hclient, hserver, hspec⟩) (h k.id)
  · intro h cid hmem
    rcases (mem_incompatibleContractConnectors_iff A cid).1 hmem with
      ⟨k, hk, rfl, client, server, hclient, hserver, hnot⟩
    exact hnot (h k hk client server hclient hserver)

theorem contractsOk_eq_true_iff (A : Architecture) :
    contractsOk A = true ↔ ContractsOkSpec A := by
  unfold contractsOk
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [missingContractConnectors_nil_iff,
    incompatibleContractConnectors_nil_iff]
  constructor
  · rintro ⟨hm, hi⟩ k hk
    exact ⟨(hm k hk).1, (hm k hk).2, hi k hk⟩
  · intro h
    exact ⟨fun k hk => ⟨(h k hk).1, (h k hk).2.1⟩, fun k hk => (h k hk).2.2⟩

end Architecture
