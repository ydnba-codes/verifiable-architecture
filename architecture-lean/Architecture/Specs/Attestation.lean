import Architecture.Semantics.Attestation
import Architecture.Specs.Common

namespace Architecture

/-- Independent specification of attester lookup: `o` is the first attester in
`A.attesters` with identifier `issuer`, or `none` when no such attester exists. -/
def AttesterLookup (A : Architecture) (issuer : Id) : Option Attester → Prop
  | some att => FirstWhere (fun x : Attester => x.id = issuer) A.attesters att
  | none => FirstMatch (fun x : Attester => x.id = issuer) A.attesters none

/-- Independent specification of assessment signature validity: there is a
named issuer resolving to a declared attester whose configured algorithm and
key produce exactly the recorded signature over the canonical payload. -/
def AssessmentSignatureValidSpec (A : Architecture) (a : Assessment) : Prop :=
  ∃ issuer sig att,
    a.issuer = some issuer ∧ a.signature = some sig ∧
      AttesterLookup A issuer (some att) ∧
        ((att.algorithm = "hmac-sha256" ∧
            sig = signAssessmentHmac att.publicKey a) ∨
          (att.algorithm ≠ "hmac-sha256" ∧
            att.algorithm = "sha256-envelope" ∧
            sig = signAssessmentSha256Envelope att.publicKey a))

/-- Independent specification of the attestation policy: every assessment in
`A.assessments` has a valid signature. -/
def AttestationsOkSpec (A : Architecture) : Prop :=
  ∀ a ∈ A.assessments, AssessmentSignatureValidSpec A a

theorem attesterFor_eq_iff (A : Architecture) (issuer : Id)
    (o : Option Attester) :
    attesterFor A issuer = o ↔ AttesterLookup A issuer o := by
  unfold attesterFor AttesterLookup
  cases o with
  | none =>
      rw [find?_eq_none_iff_firstMatch]
      simp [FirstMatch, beq_iff_eq]
  | some att =>
      rw [find?_eq_some_iff_firstWhere]
      simp [FirstWhere, beq_iff_eq]

theorem assessmentSignatureValid_eq_true_iff (A : Architecture)
    (a : Assessment) :
    assessmentSignatureValid A a = true ↔
      AssessmentSignatureValidSpec A a := by
  unfold assessmentSignatureValid AssessmentSignatureValidSpec
  cases hi : a.issuer with
  | none => simp
  | some issuer =>
      cases hs : a.signature with
      | none => simp
      | some sig =>
          dsimp only
          cases hl : attesterFor A issuer with
          | none =>
              constructor
              · intro h; simp at h
              · rintro ⟨issuer', sig', att', hiss, hsig', hlook, _⟩
                injection hiss with hissEq
                subst hissEq
                have hfw : FirstWhere (fun x : Attester => x.id = issuer)
                    A.attesters att' := by
                  simpa [AttesterLookup] using hlook
                have hcontra : attesterFor A issuer = some att' :=
                  (attesterFor_eq_iff A issuer (some att')).2 hfw
                rw [hl] at hcontra
                simp at hcontra
          | some att =>
              have hlookSome : FirstWhere (fun x : Attester => x.id = issuer)
                  A.attesters att := (attesterFor_eq_iff A issuer (some att)).1 hl
              dsimp only
              by_cases hhmac : att.algorithm = "hmac-sha256"
              · have hb : (att.algorithm == "hmac-sha256") = true :=
                  beq_iff_eq.2 hhmac
                rw [ite_eq_left hb]
                constructor
                · intro hsig
                  rw [beq_eq_true_iff_eq] at hsig
                  exact ⟨issuer, sig, att, rfl, rfl, hlookSome,
                    Or.inl ⟨hhmac, hsig⟩⟩
                · rintro ⟨issuer', sig', att', hiss, hsig', hlook, hcases⟩
                  injection hiss with hissEq
                  subst hissEq
                  injection hsig' with hsigEq
                  subst hsigEq
                  have hfw : FirstWhere (fun x : Attester => x.id = issuer)
                      A.attesters att' := by
                    simpa [AttesterLookup] using hlook
                  have hattEq : att' = att := firstWhere_unique hfw hlookSome
                  subst hattEq
                  rcases hcases with ⟨_, h⟩ | ⟨hne, _, _⟩
                  · rw [beq_eq_true_iff_eq]
                    exact h
                  · exact absurd hhmac hne
              · have hneg : ¬ (att.algorithm == "hmac-sha256") = true := by
                  intro h; exact hhmac (beq_iff_eq.1 h)
                rw [ite_eq_right hneg]
                by_cases hsha : att.algorithm = "sha256-envelope"
                · have hbeq : (att.algorithm == "sha256-envelope") = true :=
                    beq_iff_eq.2 hsha
                  rw [ite_eq_left hbeq]
                  constructor
                  · intro hsig
                    rw [beq_eq_true_iff_eq] at hsig
                    exact ⟨issuer, sig, att, rfl, rfl, hlookSome,
                      Or.inr ⟨hhmac, hsha, hsig⟩⟩
                  · rintro ⟨issuer', sig', att', hiss, hsig', hlook, hcases⟩
                    injection hiss with hissEq
                    subst hissEq
                    injection hsig' with hsigEq
                    subst hsigEq
                    have hfw : FirstWhere (fun x : Attester => x.id = issuer)
                        A.attesters att' := by
                      simpa [AttesterLookup] using hlook
                    have hattEq : att' = att := firstWhere_unique hfw hlookSome
                    subst hattEq
                    rcases hcases with ⟨halg, _⟩ | ⟨_, _, h⟩
                    · exact absurd halg hhmac
                    · rw [beq_eq_true_iff_eq]
                      exact h
                · have hneg2 : ¬ (att.algorithm == "sha256-envelope") = true := by
                    intro h; exact hsha (beq_iff_eq.1 h)
                  rw [ite_eq_right hneg2]
                  constructor
                  · intro h; exact absurd h (by simp)
                  · rintro ⟨issuer', sig', att', hiss, hsig', hlook, hcases⟩
                    injection hiss with hissEq
                    subst hissEq
                    have hfw : FirstWhere (fun x : Attester => x.id = issuer)
                        A.attesters att' := by
                      simpa [AttesterLookup] using hlook
                    have hattEq : att' = att := firstWhere_unique hfw hlookSome
                    subst hattEq
                    rcases hcases with ⟨halg, _⟩ | ⟨_, halg, _⟩
                    · exact absurd halg hhmac
                    · exact absurd halg hsha

theorem mem_unverifiedAttestationAssessments_iff {A : Architecture}
    {a : Assessment} :
    a ∈ unverifiedAttestationAssessments A ↔
      a ∈ A.assessments ∧ assessmentSignatureValid A a = false := by
  simp [unverifiedAttestationAssessments, List.mem_filter]

theorem attestationsOk_eq_true_iff (A : Architecture) :
    attestationsOk A = true ↔ AttestationsOkSpec A := by
  unfold attestationsOk AttestationsOkSpec
  rw [unverifiedAttestationAssessments, beq_iff_eq, List.filter_eq_nil_iff]
  constructor
  · intro h a ha
    have hnot : ¬ (!assessmentSignatureValid A a) = true := h a ha
    have htrue : assessmentSignatureValid A a = true := by
      cases hb : assessmentSignatureValid A a with
      | true => rfl
      | false => exact absurd (by simp [hb]) hnot
    exact (assessmentSignatureValid_eq_true_iff A a).1 htrue
  · intro h a ha
    have htrue := (assessmentSignatureValid_eq_true_iff A a).2 (h a ha)
    simp [htrue]

end Architecture
