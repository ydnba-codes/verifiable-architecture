import Std

namespace Architecture

/-- A value `a` is the first element of `l` satisfying `p`: it satisfies `p`,
and every element before it in `l` fails `p`. -/
def FirstWhere {α : Type} (p : α → Prop) (l : List α) (a : α) : Prop :=
  p a ∧ ∃ pre post, l = pre ++ a :: post ∧ ∀ x ∈ pre, ¬ p x

/-- Option-level first match specification for `List.find?`. -/
def FirstMatch {α : Type} (p : α → Prop) (l : List α) : Option α → Prop
  | some a => FirstWhere p l a
  | none => ∀ x ∈ l, ¬ p x

theorem firstWhere_head {α : Type} {p : α → Prop} {a : α} {rest : List α}
    (h : p a) : FirstWhere p (a :: rest) a := by
  refine ⟨h, [], rest, rfl, ?_⟩
  simp

theorem firstWhere_tail {α : Type} {p : α → Prop} {a b : α} {rest : List α}
    (hpa : ¬ p a) (h : FirstWhere p rest b) :
    FirstWhere p (a :: rest) b := by
  rcases h with ⟨hpb, pre, post, rfl, hpre⟩
  refine ⟨hpb, a :: pre, post, rfl, ?_⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hpa
  · exact hpre x hx

theorem find?_eq_some_iff_firstWhere {α : Type} {p : α → Bool} {l : List α} {a : α} :
    l.find? p = some a ↔ FirstWhere (fun x => p x = true) l a := by
  induction l generalizing a with
  | nil =>
      constructor
      · intro h; simp [List.find?] at h
      · rintro ⟨_, pre, post, h, _⟩; simp at h
  | cons b rest ih =>
      by_cases hp : p b = true
      · have hfind : (b :: rest).find? p = some b := by simp [List.find?, hp]
        constructor
        · intro h
          rw [hfind] at h
          injection h with hba
          subst hba
          exact firstWhere_head hp
        · intro h
          rw [hfind]
          congr 1
          rcases h with ⟨hpa, pre, post, heq, hpre⟩
          cases pre with
          | nil =>
              simp at heq
              exact heq.1
          | cons x pre =>
              simp at heq
              rcases heq with ⟨rfl, rfl⟩
              exact absurd hp (hpre b (by simp))
      · have hp' : p b = false := by cases h : p b <;> simp_all
        have hfind : (b :: rest).find? p = rest.find? p := by simp [List.find?, hp']
        rw [hfind, ih]
        constructor
        · intro h
          exact firstWhere_tail (by simp [hp']) h
        · intro h
          rcases h with ⟨hpa, pre, post, heq, hpre⟩
          cases pre with
          | nil =>
              simp at heq
              rcases heq with ⟨rfl, rfl⟩
              exact absurd hpa hp
          | cons x pre =>
              simp at heq
              rcases heq with ⟨rfl, rfl⟩
              exact ⟨hpa, pre, post, rfl, fun y hy => hpre y (by simp [hy])⟩

theorem find?_eq_none_iff_firstMatch {α : Type} {p : α → Bool} {l : List α} :
    l.find? p = none ↔ FirstMatch (fun x => p x = true) l none := by
  induction l with
  | nil => simp [List.find?, FirstMatch]
  | cons b rest ih =>
      by_cases hp : p b = true
      · have hfind : (b :: rest).find? p = some b := by simp [List.find?, hp]
        simp [hfind, hp, FirstMatch]
      · have hp' : p b = false := by cases h : p b <;> simp_all
        have hfind : (b :: rest).find? p = rest.find? p := by simp [List.find?, hp']
        rw [hfind, ih]
        simp only [FirstMatch]
        constructor
        · intro h x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simp [hp']
          · exact h x hx
        · intro h x hx
          exact h x (List.mem_cons_of_mem b hx)


theorem firstWhere_unique {α : Type} {p : α → Prop} {l : List α} {a b : α}
    (ha : FirstWhere p l a) (hb : FirstWhere p l b) : a = b := by
  classical
  let pb : α → Bool := fun x => decide (p x)
  have ha' : FirstWhere (fun x => pb x = true) l a := by
    simpa [pb] using ha
  have hb' : FirstWhere (fun x => pb x = true) l b := by
    simpa [pb] using hb
  have hfa := (find?_eq_some_iff_firstWhere (p := pb) (l := l) (a := a)).2 ha'
  have hfb := (find?_eq_some_iff_firstWhere (p := pb) (l := l) (a := b)).2 hb'
  rw [hfa] at hfb
  exact Option.some.inj hfb

/-- Turn an equality-based predicate into a proposition. -/
theorem beq_eq_true_iff_eq {α : Type} [BEq α] [LawfulBEq α] {a b : α} :
    (a == b) = true ↔ a = b := beq_iff_eq

end Architecture

namespace ListSpec

theorem nodup_eraseDups_aux {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : Nat) (l : List α), l.length = n → l.eraseDups.Nodup := by
  intro n
  refine Nat.strongRecOn n (fun n ih l hl => ?_)
  match l with
  | [] => simp
  | a :: t =>
    rw [List.eraseDups_cons]
    rw [List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_eraseDups, List.mem_filter] at hmem
      have hb := hmem.2
      simp at hb
    · apply ih (List.filter (fun b => !b == a) t).length
      · have hle := List.length_filter_le (fun b => !b == a) t
        simp only [List.length_cons] at hl
        omega
      · rfl

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup := nodup_eraseDups_aux l.length l rfl

theorem nodup_length_eq_of_mem_iff {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hmem : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁.length = l₂.length := by
  exact List.Perm.length_eq ((List.perm_ext_iff_of_nodup h₁ h₂).2 hmem)

end ListSpec

namespace Architecture

theorem firstWhere_mem {α : Type} {p : α → Prop} {l : List α} {a : α}
    (h : FirstWhere p l a) : a ∈ l := by
  rcases h with ⟨_, pre, post, rfl, _⟩
  simp

end Architecture
