import Architecture.Semantics.Governance

namespace Architecture

open Lean

/-! Independent declarative specifications for governance checks. These
definitions use only model fields and logical connectives, not the executable
filter/map implementations. -/

def OwnerPrincipalViolationSpec (A : Architecture) (o : OwnerOf) : Prop :=
  (o ∈ A.componentOwners ∨ o ∈ A.goalOwners ∨ o ∈ A.decisionOwners) ∧
    ¬ ∃ p ∈ A.principals, p.id = o.owner

def MissingDecisionRecordSpec (A : Architecture) (d : Id) : Prop :=
  ∃ dec ∈ A.decisions, dec.id = d ∧
    ¬ ∃ r ∈ A.decisionRecords, r.decision = d ∧ r.status = .accepted

def MissingDecisionLinkSpec (A : Architecture) (d : Id) : Prop :=
  ∃ dec ∈ A.decisions, dec.id = d ∧
    ¬ ∃ l ∈ A.decisionLinks, l.decision = d

def ExpiredWaiverSpec (A : Architecture) (wid : Id) : Prop :=
  ∃ w ∈ A.waivers, w.id = wid ∧ w.expiresAt < A.asOf

def RetiredComponentInUseSpec (A : Architecture) (cid : Id) : Prop :=
  ∃ l ∈ A.lifecycle, l.component = cid ∧ l.state = .retired ∧
    ∃ p ∈ A.placements, p.component = cid

def DeprecatedWithoutReplacementSpec (A : Architecture) (cid : Id) : Prop :=
  ∃ l ∈ A.lifecycle, l.component = cid ∧ l.state = .deprecated ∧
    l.replacedBy = none

def IncompleteMigrationSpec (A : Architecture) (mid : Id) : Prop :=
  ∃ m ∈ A.migrations, m.id = mid ∧
    (m.status = .planned ∨ m.status = .inProgress)

theorem mem_ownerPrincipalViolations_iff (A : Architecture) (o : OwnerOf) :
    o ∈ ownerPrincipalViolations A ↔ OwnerPrincipalViolationSpec A o := by
  unfold ownerPrincipalViolations OwnerPrincipalViolationSpec principalDeclared
  simp [List.mem_filter, List.mem_append]
  grind

theorem mem_missingDecisionRecords_iff (A : Architecture) (d : Id) :
    d ∈ missingDecisionRecords A ↔ MissingDecisionRecordSpec A d := by
  unfold missingDecisionRecords MissingDecisionRecordSpec
  simp [List.mem_map, List.mem_filter]
  grind

theorem mem_missingDecisionLinks_iff (A : Architecture) (d : Id) :
    d ∈ missingDecisionLinks A ↔ MissingDecisionLinkSpec A d := by
  unfold missingDecisionLinks MissingDecisionLinkSpec
  simp [List.mem_map, List.mem_filter]
  grind

theorem mem_expiredWaivers_iff (A : Architecture) (wid : Id) :
    wid ∈ expiredWaivers A ↔ ExpiredWaiverSpec A wid := by
  unfold expiredWaivers ExpiredWaiverSpec
  simp [List.mem_map, List.mem_filter]
  grind

theorem mem_retiredComponentsInUse_iff (A : Architecture) (cid : Id) :
    cid ∈ retiredComponentsInUse A ↔ RetiredComponentInUseSpec A cid := by
  unfold retiredComponentsInUse RetiredComponentInUseSpec
  simp [List.mem_map, List.mem_filter]
  grind

theorem mem_deprecatedWithoutReplacement_iff (A : Architecture) (cid : Id) :
    cid ∈ deprecatedWithoutReplacement A ↔
      DeprecatedWithoutReplacementSpec A cid := by
  unfold deprecatedWithoutReplacement DeprecatedWithoutReplacementSpec
  simp [List.mem_map, List.mem_filter]
  grind

theorem mem_incompleteMigrations_iff (A : Architecture) (mid : Id) :
    mid ∈ incompleteMigrations A ↔ IncompleteMigrationSpec A mid := by
  unfold incompleteMigrations IncompleteMigrationSpec
  simp [List.mem_map, List.mem_filter]
  grind

theorem governancePolicyOk_eq_true_iff (A : Architecture) :
    governancePolicyOk A = true ↔
      (∀ o, ¬ OwnerPrincipalViolationSpec A o) ∧
      (∀ d, ¬ MissingDecisionRecordSpec A d) ∧
      (∀ d, ¬ MissingDecisionLinkSpec A d) ∧
      (∀ w, ¬ ExpiredWaiverSpec A w) ∧
      (∀ c, ¬ RetiredComponentInUseSpec A c) ∧
      (∀ c, ¬ DeprecatedWithoutReplacementSpec A c) := by
  unfold governancePolicyOk
  simp [Bool.and_eq_true, List.eq_nil_iff_forall_not_mem,
    mem_ownerPrincipalViolations_iff, mem_missingDecisionRecords_iff,
    mem_missingDecisionLinks_iff, mem_expiredWaivers_iff,
    mem_retiredComponentsInUse_iff, mem_deprecatedWithoutReplacement_iff]
  simp only [and_assoc]

end Architecture
