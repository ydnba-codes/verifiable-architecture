import Architecture.Semantics.Evidence

namespace Architecture

def EvidenceSourceDeclaredSpec (A : Architecture) (source : Id) : Prop :=
  ∃ s ∈ A.evidenceSources, s.id = source

def AssessmentFreshSpec (A : Architecture) (a : Assessment) : Prop :=
  a.recordedAt ≤ A.asOf ∧
    (a.expiresAt = none ∨
      ∃ e, a.expiresAt = some e ∧ A.asOf ≤ e)

def AssessmentProvenanceSpec (A : Architecture) (a : Assessment) : Prop :=
  EvidenceSourceDeclaredSpec A a.source ∧
    a.artifactVersion = A.modelVersion ∧
    AssessmentFreshSpec A a

theorem evidenceSourceDeclared_eq_true_iff (A : Architecture) (source : Id) :
    evidenceSourceDeclared A source = true ↔
      EvidenceSourceDeclaredSpec A source := by
  unfold evidenceSourceDeclared EvidenceSourceDeclaredSpec
  simp [List.any_eq_true, beq_iff_eq]

theorem assessmentFresh_eq_true_iff (A : Architecture) (a : Assessment) :
    assessmentFresh A a = true ↔ AssessmentFreshSpec A a := by
  unfold assessmentFresh AssessmentFreshSpec
  cases a.expiresAt with
  | none => simp
  | some e => simp

theorem assessmentProvenanceValid_eq_true_iff (A : Architecture) (a : Assessment) :
    assessmentProvenanceValid A a = true ↔
      AssessmentProvenanceSpec A a := by
  unfold assessmentProvenanceValid AssessmentProvenanceSpec
  rw [Bool.and_eq_true, Bool.and_eq_true,
    evidenceSourceDeclared_eq_true_iff, assessmentFresh_eq_true_iff]
  simp [beq_iff_eq, and_assoc]

end Architecture
