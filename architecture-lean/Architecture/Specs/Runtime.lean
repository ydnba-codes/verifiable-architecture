import Architecture.Semantics.Runtime
import Architecture.Specs.Common

namespace Architecture

def ExpectedArtifactVersionSpec (A : Architecture) (c : Id) (n : Nat) : Prop :=
  (∃ a : ComponentArtifact,
      FirstWhere (fun x : ComponentArtifact => x.component = c)
        A.componentArtifacts a ∧ a.version = n) ∨
    (FirstMatch (fun x : ComponentArtifact => x.component = c)
        A.componentArtifacts none ∧ n = A.modelVersion)

def ExpectedArtifactDigestSpec (A : Architecture) (c : Id) :
    Option String → Prop
  | some d =>
      ∃ a : ComponentArtifact,
        FirstWhere (fun x : ComponentArtifact => x.component = c)
          A.componentArtifacts a ∧ a.digest = some d
  | none =>
      FirstMatch (fun x : ComponentArtifact => x.component = c)
          A.componentArtifacts none ∨
        ∃ a : ComponentArtifact,
          FirstWhere (fun x : ComponentArtifact => x.component = c)
            A.componentArtifacts a ∧ a.digest = none

def DeclaredEnvironmentSpec (A : Architecture) (unit : Id) :
    Option Id → Prop
  | some e =>
      ∃ eu : EnvironmentUnit,
        FirstWhere (fun x : EnvironmentUnit => x.unit = unit)
          A.environmentUnits eu ∧ eu.environment = e
  | none =>
      FirstMatch (fun x : EnvironmentUnit => x.unit = unit)
        A.environmentUnits none

def PlacedSpec (A : Architecture) (obs : RuntimeObservation) : Prop :=
  ∃ p ∈ A.placements, p.component = obs.component ∧ p.unit = obs.unit

def SamePairSpec (c u : Id) (obs : RuntimeObservation) : Prop :=
  obs.component = c ∧ obs.unit = u

def PairCountSpec (observations : List RuntimeObservation) (c u : Id) : Prop :=
  (observations.filter (fun o => o.component == c && o.unit == u)).length > 1

def PairConflictSpec (observations : List RuntimeObservation) (c u : Id) : Prop :=
  PairCountSpec observations c u ∧
    let matching := observations.filter
      (fun o => o.component == c && o.unit == u)
    (matching.map RuntimeObservation.artifactVersion).eraseDups.length > 1 ∨
      (matching.map RuntimeObservation.digest).eraseDups.length > 1

def ObsIssueSpec (A : Architecture) (now maxAge : Nat)
    (requireProvenance : Bool) (obs : RuntimeObservation) :
    RuntimeIssue → Prop
  | .unknownComponent c =>
      ¬ obs.component ∈ A.components ∧ c = obs.component
  | .unknownUnit u =>
      obs.component ∈ A.components ∧ ¬ obs.unit ∈ A.deploymentUnits ∧
        u = obs.unit
  | .unplacedObservation c u =>
      obs.component ∈ A.components ∧ obs.unit ∈ A.deploymentUnits ∧
        ¬ PlacedSpec A obs ∧ c = obs.component ∧ u = obs.unit
  | .versionMismatch c expected actual =>
      obs.component ∈ A.components ∧ obs.unit ∈ A.deploymentUnits ∧
        PlacedSpec A obs ∧ c = obs.component ∧
        ∃ n, ExpectedArtifactVersionSpec A obs.component n ∧
          expected = n ∧ actual = obs.artifactVersion ∧ obs.artifactVersion ≠ n
  | .digestMismatch c expected actual =>
      obs.component ∈ A.components ∧ obs.unit ∈ A.deploymentUnits ∧
        PlacedSpec A obs ∧ c = obs.component ∧
        ∃ exp, ExpectedArtifactDigestSpec A obs.component (some exp) ∧
          expected = exp ∧ actual =
            (match obs.digest with | some a => a | none => "") ∧
          (match obs.digest with | some a => a ≠ exp | none => True)
  | .environmentMismatch c unit expected actual =>
      obs.component ∈ A.components ∧ obs.unit ∈ A.deploymentUnits ∧
        PlacedSpec A obs ∧ c = obs.component ∧ unit = obs.unit ∧
        obs.environment = some actual ∧
        DeclaredEnvironmentSpec A obs.unit (some expected) ∧ expected ≠ actual
  | .missingObservationSource c unit =>
      requireProvenance = true ∧ obs.source = none ∧
        c = obs.component ∧ unit = obs.unit
  | .missingObservationTimestamp c unit =>
      requireProvenance = true ∧ obs.collectedAt = none ∧
        c = obs.component ∧ unit = obs.unit
  | .futureObservation c unit t =>
      requireProvenance = true ∧ obs.collectedAt = some t ∧ t > now ∧
        c = obs.component ∧ unit = obs.unit
  | .staleObservation c unit age maxA =>
      requireProvenance = true ∧
        ∃ t, obs.collectedAt = some t ∧ t ≤ now ∧ now > t + maxAge ∧
          c = obs.component ∧ unit = obs.unit ∧ age = now - t ∧ maxA = maxAge
  | _ => False

def MissingPlacementSpec (A : Architecture)
    (observations : List RuntimeObservation) (c u : Id) : Prop :=
  (∃ p ∈ A.placements, p.component = c ∧ p.unit = u) ∧
    ¬ ∃ obs ∈ observations, obs.component = c ∧ obs.unit = u

def MissingComponentSpec (A : Architecture)
    (observations : List RuntimeObservation) (c : Id) : Prop :=
  c ∈ A.components ∧
    (¬ ∃ obs ∈ observations, obs.component = c) ∧
    (¬ ∃ p ∈ A.placements, p.component = c)

def RuntimeIssueSpec (A : Architecture) (now maxAge : Nat)
    (requireProvenance : Bool) (observations : List RuntimeObservation) :
    RuntimeIssue → Prop
  | .duplicateObservation c u => PairCountSpec observations c u
  | .conflictingObservation c u => PairConflictSpec observations c u
  | .missingPlacement c u => MissingPlacementSpec A observations c u
  | .missingComponent c => MissingComponentSpec A observations c
  | issue => ∃ obs ∈ observations, ObsIssueSpec A now maxAge requireProvenance obs issue

end Architecture

namespace Architecture

theorem expectedArtifactVersion_eq_iff (A : Architecture) (c : Id) (n : Nat) :
    expectedArtifactVersion A c = n ↔ ExpectedArtifactVersionSpec A c n := by
  unfold expectedArtifactVersion ExpectedArtifactVersionSpec
  cases h : A.componentArtifacts.find? (fun a => a.component == c) with
  | none =>
      have hnoneRaw := (find?_eq_none_iff_firstMatch
        (p := fun a : ComponentArtifact => a.component == c)
        (l := A.componentArtifacts)).1 h
      have hnone : FirstMatch (fun x : ComponentArtifact => x.component = c)
          A.componentArtifacts none := by simpa [beq_iff_eq] using hnoneRaw
      constructor
      · intro hn
        exact Or.inr ⟨hnone, hn.symm⟩
      · rintro (⟨a, hfw, hav⟩ | ⟨_, hn⟩)
        · have hfw' : FirstWhere (fun x : ComponentArtifact => x.component = c)
              A.componentArtifacts a := by simpa [beq_iff_eq] using hfw
          exact absurd hfw'.1 (hnone a (firstWhere_mem hfw'))
        · exact hn.symm
  | some a =>
      have hsomeRaw := (find?_eq_some_iff_firstWhere
        (p := fun a : ComponentArtifact => a.component == c)
        (l := A.componentArtifacts) (a := a)).1 h
      have hsome : FirstWhere (fun x : ComponentArtifact => x.component = c)
          A.componentArtifacts a := by simpa [beq_iff_eq] using hsomeRaw
      constructor
      · intro hn
        exact Or.inl ⟨a, hsome, hn⟩
      · rintro (⟨a', hfw', hav⟩ | ⟨hnone, hn⟩)
        · have heq := firstWhere_unique hfw' hsome
          subst heq
          exact hav
        · exact absurd hsome.1 (hnone a (firstWhere_mem hsome))

theorem expectedArtifactDigest_eq_iff (A : Architecture) (c : Id)
    (o : Option String) :
    expectedArtifactDigest A c = o ↔ ExpectedArtifactDigestSpec A c o := by
  unfold expectedArtifactDigest ExpectedArtifactDigestSpec
  cases h : A.componentArtifacts.find? (fun a => a.component == c) with
  | none =>
      have hnoneRaw := (find?_eq_none_iff_firstMatch
        (p := fun a : ComponentArtifact => a.component == c)
        (l := A.componentArtifacts)).1 h
      have hnone : FirstMatch (fun x : ComponentArtifact => x.component = c)
          A.componentArtifacts none := by simpa [beq_iff_eq] using hnoneRaw
      cases o with
      | none =>
          constructor
          · intro _; exact Or.inl hnone
          · intro _; rfl
      | some d =>
          constructor
          · intro hnoneSome; simp at hnoneSome
          · rintro ⟨a, hfw, _⟩
            have hfw' : FirstWhere (fun x : ComponentArtifact => x.component = c)
                A.componentArtifacts a := by simpa [beq_iff_eq] using hfw
            exact absurd hfw'.1 (hnone a (firstWhere_mem hfw'))
  | some a =>
      have hsomeRaw := (find?_eq_some_iff_firstWhere
        (p := fun a : ComponentArtifact => a.component == c)
        (l := A.componentArtifacts) (a := a)).1 h
      have hsome : FirstWhere (fun x : ComponentArtifact => x.component = c)
          A.componentArtifacts a := by simpa [beq_iff_eq] using hsomeRaw
      cases o with
      | none =>
          constructor
          · intro hd
            right
            exact ⟨a, hsome, hd⟩
          · intro hd
            rcases hd with hn | ⟨a', hfw', hd⟩
            · exact absurd hsome.1 (hn a (firstWhere_mem hsome))
            · have heq := firstWhere_unique hfw' hsome
              subst heq
              exact hd
      | some d =>
          constructor
          · intro hd
            exact ⟨a, hsome, hd⟩
          · rintro ⟨a', hfw', hd⟩
            have heq := firstWhere_unique hfw' hsome
            subst heq
            exact hd

end Architecture

namespace Architecture

theorem declaredEnvironmentOfUnit_eq_iff (A : Architecture) (unit : Id)
    (o : Option Id) :
    declaredEnvironmentOfUnit A unit = o ↔ DeclaredEnvironmentSpec A unit o := by
  unfold declaredEnvironmentOfUnit DeclaredEnvironmentSpec
  cases o with
  | none =>
      rw [Option.map_eq_none_iff, find?_eq_none_iff_firstMatch]
      simp [FirstMatch, beq_iff_eq]
  | some e =>
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨eu, hfind, rfl⟩
        have hfw := (find?_eq_some_iff_firstWhere
          (p := fun x : EnvironmentUnit => x.unit == unit)
          (l := A.environmentUnits) (a := eu)).1 hfind
        exact ⟨eu, by simpa [beq_iff_eq] using hfw, rfl⟩
      · rintro ⟨eu, hfw, rfl⟩
        refine ⟨eu, ?_, rfl⟩
        exact (find?_eq_some_iff_firstWhere
          (p := fun x : EnvironmentUnit => x.unit == unit)
          (l := A.environmentUnits) (a := eu)).2
          (by simpa [beq_iff_eq] using hfw)

end Architecture


namespace Architecture

theorem mem_ite_list {α : Type} (p : Prop) [Decidable p] {x : α} {l₁ l₂ : List α} :
    x ∈ (if p then l₁ else l₂) ↔ if p then x ∈ l₁ else x ∈ l₂ := by
  by_cases h : p <;> simp [h]

theorem ite_prop_cases (p : Prop) [Decidable p] (A B : Prop) :
    (if p then A else B) ↔ (p ∧ A) ∨ (¬ p ∧ B) := by
  by_cases h : p <;> simp [h]

def RuntimeIssue.tag : RuntimeIssue → Nat
  | .unknownComponent _ => 0
  | .unknownUnit _ => 1
  | .unplacedObservation _ _ => 2
  | .versionMismatch _ _ _ => 3
  | .digestMismatch _ _ _ => 4
  | .environmentMismatch _ _ _ _ => 5
  | .missingPlacement _ _ => 6
  | .missingComponent _ => 7
  | .duplicateObservation _ _ => 8
  | .conflictingObservation _ _ => 9
  | .missingObservationSource _ _ => 10
  | .missingObservationTimestamp _ _ => 11
  | .futureObservation _ _ _ => 12
  | .staleObservation _ _ _ _ => 13

theorem mem_runtimeVersionIssues_tag (A : Architecture) (obs : RuntimeObservation)
    {issue : RuntimeIssue} (h : issue ∈ runtimeVersionIssues A obs) :
    issue.tag = 3 := by
  unfold runtimeVersionIssues at h
  by_cases hc : (obs.artifactVersion != expectedArtifactVersion A obs.component) = true
  · simp [hc] at h
    subst h
    rfl
  · simp [hc] at h

theorem mem_runtimeDigestIssues_tag (A : Architecture) (obs : RuntimeObservation)
    {issue : RuntimeIssue} (h : issue ∈ runtimeDigestIssues A obs) :
    issue.tag = 4 := by
  unfold runtimeDigestIssues at h
  cases he : expectedArtifactDigest A obs.component with
  | none => simp [he] at h
  | some expected =>
      cases hd : obs.digest with
      | none =>
          simp [he, hd] at h
          subst h
          rfl
      | some actual =>
          by_cases hc : (expected == actual) = true
          · simp [he, hd, hc] at h
          · simp [he, hd, hc] at h
            subst h
            rfl

theorem mem_runtimeEnvironmentIssues_tag (A : Architecture) (obs : RuntimeObservation)
    {issue : RuntimeIssue} (h : issue ∈ runtimeEnvironmentIssues A obs) :
    issue.tag = 5 := by
  unfold runtimeEnvironmentIssues at h
  cases he : obs.environment with
  | none => simp [he] at h
  | some actual =>
      cases hd : declaredEnvironmentOfUnit A obs.unit with
      | none => simp [he, hd] at h
      | some expected =>
          by_cases hc : (actual == expected) = true
          · simp [he, hd, hc] at h
          · simp [he, hd, hc] at h
            subst h
            rfl

theorem mem_runtimeSourceIssues_tag (obs : RuntimeObservation)
    {issue : RuntimeIssue} (h : issue ∈ runtimeSourceIssues obs) :
    issue.tag = 10 := by
  unfold runtimeSourceIssues at h
  cases hs : obs.source with
  | some _ => simp [hs] at h
  | none =>
      simp [hs] at h
      subst h
      rfl

theorem mem_runtimeTimestampIssues_tag (now maxAge : Nat) (obs : RuntimeObservation)
    {issue : RuntimeIssue} (h : issue ∈ runtimeTimestampIssues now maxAge obs) :
    issue.tag = 11 ∨ issue.tag = 12 ∨ issue.tag = 13 := by
  unfold runtimeTimestampIssues at h
  cases ht : obs.collectedAt with
  | none =>
      simp [ht] at h
      subst h
      exact Or.inl rfl
  | some t =>
      by_cases hfuture : t > now
      · simp [ht, hfuture] at h
        subst h
        exact Or.inr (Or.inl rfl)
      · by_cases hstale : now > t + maxAge
        · simp [ht, hfuture, hstale] at h
          subst h
          exact Or.inr (Or.inr rfl)
        · simp [ht, hfuture, hstale] at h

end Architecture

namespace Architecture

theorem mem_runtimeStructuralIssues_tag (A : Architecture) (obs : RuntimeObservation)
    {issue : RuntimeIssue} (h : issue ∈ runtimeStructuralIssues A obs) :
    issue.tag = 0 ∨ issue.tag = 1 ∨ issue.tag = 2 ∨
      issue.tag = 3 ∨ issue.tag = 4 ∨ issue.tag = 5 := by
  unfold runtimeStructuralIssues at h
  simp at h
  by_cases h1 : obs.component ∈ A.components
  · rw [ite_eq_left h1] at h
    by_cases h2 : obs.unit ∈ A.deploymentUnits
    · rw [ite_eq_left h2] at h
      by_cases h3 : ∀ (x : Placement), x ∈ A.placements →
          x.component = obs.component → ¬ x.unit = obs.unit
      · rw [ite_eq_left h3] at h
        simp only [List.mem_singleton] at h
        subst h
        exact Or.inr (Or.inr (Or.inl rfl))
      · rw [ite_eq_right h3] at h
        simp only [List.mem_append] at h
        rcases h with h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_runtimeVersionIssues_tag A obs h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_runtimeDigestIssues_tag A obs h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_runtimeEnvironmentIssues_tag A obs h)))))
    · rw [ite_eq_right h2] at h
      simp only [List.mem_singleton] at h
      subst h
      exact Or.inr (Or.inl rfl)
  · rw [ite_eq_right h1] at h
    simp only [List.mem_singleton] at h
    subst h
    exact Or.inl rfl

theorem mem_runtimeProvenanceIssues_tag (now maxAge : Nat)
    (requireProvenance : Bool) (obs : RuntimeObservation)
    {issue : RuntimeIssue} (h : issue ∈ runtimeProvenanceIssues now maxAge requireProvenance obs) :
    issue.tag = 10 ∨ issue.tag = 11 ∨ issue.tag = 12 ∨ issue.tag = 13 := by
  unfold runtimeProvenanceIssues at h
  simp at h
  rcases h with ⟨_, h | h⟩
  · exact Or.inl (mem_runtimeSourceIssues_tag obs h)
  · rcases mem_runtimeTimestampIssues_tag now maxAge obs h with h11 | h12 | h13
    · exact Or.inr (Or.inl h11)
    · exact Or.inr (Or.inr (Or.inl h12))
    · exact Or.inr (Or.inr (Or.inr h13))

end Architecture

namespace Architecture

theorem any_placements_iff (A : Architecture) (obs : RuntimeObservation) :
    A.placements.any (fun p =>
      p.component == obs.component && p.unit == obs.unit) = true ↔ PlacedSpec A obs := by
  rw [List.any_eq_true]
  unfold PlacedSpec
  constructor
  · rintro ⟨p, hp, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨p, hp, h.1, h.2⟩
  · rintro ⟨p, hp, h1, h2⟩
    exact ⟨p, hp, by simp [h1, h2]⟩

theorem runtimeStructuralIssues_of_unknownComponent (A : Architecture)
    (obs : RuntimeObservation) (hc : ¬ obs.component ∈ A.components) :
    runtimeStructuralIssues A obs = [.unknownComponent obs.component] := by
  unfold runtimeStructuralIssues
  have h : ((!A.components.contains obs.component) = true) := by simp [hc]
  rw [ite_eq_left h]

theorem runtimeStructuralIssues_of_unknownUnit (A : Architecture)
    (obs : RuntimeObservation)
    (hc : obs.component ∈ A.components) (hu : ¬ obs.unit ∈ A.deploymentUnits) :
    runtimeStructuralIssues A obs = [.unknownUnit obs.unit] := by
  unfold runtimeStructuralIssues
  have h1 : ¬ ((!A.components.contains obs.component) = true) := by simp [hc]
  rw [ite_eq_right h1]
  have h2 : ((!A.deploymentUnits.contains obs.unit) = true) := by simp [hu]
  rw [ite_eq_left h2]

theorem runtimeStructuralIssues_of_unplaced (A : Architecture)
    (obs : RuntimeObservation)
    (hc : obs.component ∈ A.components) (hu : obs.unit ∈ A.deploymentUnits)
    (hn : ¬ PlacedSpec A obs) :
    runtimeStructuralIssues A obs = [.unplacedObservation obs.component obs.unit] := by
  unfold runtimeStructuralIssues
  have h1 : ¬ ((!A.components.contains obs.component) = true) := by simp [hc]
  rw [ite_eq_right h1]
  have h2 : ¬ ((!A.deploymentUnits.contains obs.unit) = true) := by simp [hu]
  rw [ite_eq_right h2]
  have h3 : ((!A.placements.any (fun p =>
      p.component == obs.component && p.unit == obs.unit)) = true) := by
    have hany : ¬ (A.placements.any (fun p =>
        p.component == obs.component && p.unit == obs.unit) = true) := by
      intro h
      exact hn ((any_placements_iff A obs).1 h)
    simp [hany]
  rw [ite_eq_left h3]

theorem runtimeStructuralIssues_of_placed (A : Architecture)
    (obs : RuntimeObservation)
    (hc : obs.component ∈ A.components) (hu : obs.unit ∈ A.deploymentUnits)
    (hp : PlacedSpec A obs) :
    runtimeStructuralIssues A obs =
      runtimeVersionIssues A obs ++ runtimeDigestIssues A obs ++ runtimeEnvironmentIssues A obs := by
  unfold runtimeStructuralIssues
  have h1 : ¬ ((!A.components.contains obs.component) = true) := by simp [hc]
  rw [ite_eq_right h1]
  have h2 : ¬ ((!A.deploymentUnits.contains obs.unit) = true) := by simp [hu]
  rw [ite_eq_right h2]
  have h3 : ¬ ((!A.placements.any (fun p =>
      p.component == obs.component && p.unit == obs.unit)) = true) := by
    have hany : A.placements.any (fun p =>
        p.component == obs.component && p.unit == obs.unit) = true :=
      (any_placements_iff A obs).2 hp
    simp [hany]
  rw [ite_eq_right h3]

theorem runtimeProvenanceIssues_of_false (now maxAge : Nat)
    (requireProvenance : Bool) (obs : RuntimeObservation)
    (h : requireProvenance = false) :
    runtimeProvenanceIssues now maxAge requireProvenance obs = [] := by
  unfold runtimeProvenanceIssues
  simp [h]

theorem runtimeProvenanceIssues_of_true (now maxAge : Nat)
    (requireProvenance : Bool) (obs : RuntimeObservation)
    (h : requireProvenance = true) :
    runtimeProvenanceIssues now maxAge requireProvenance obs =
      runtimeSourceIssues obs ++ runtimeTimestampIssues now maxAge obs := by
  unfold runtimeProvenanceIssues
  simp [h]

theorem not_mem_runtimeStructuralIssues_of_tag_gt (A : Architecture)
    (obs : RuntimeObservation) {issue : RuntimeIssue} (h : issue.tag > 5) :
    issue ∉ runtimeStructuralIssues A obs := by
  intro hm
  rcases mem_runtimeStructuralIssues_tag A obs hm with h0 | h1 | h2 | h3 | h4 | h5 <;>
    omega

theorem not_mem_runtimeProvenanceIssues_of_tag_lt (now maxAge : Nat)
    (requireProvenance : Bool) (obs : RuntimeObservation)
    {issue : RuntimeIssue} (h : issue.tag < 10) :
    issue ∉ runtimeProvenanceIssues now maxAge requireProvenance obs := by
  intro hm
  rcases mem_runtimeProvenanceIssues_tag now maxAge requireProvenance obs hm with
    h10 | h11 | h12 | h13 <;> omega

theorem not_mem_structural_tail_of_tag_ne (A : Architecture)
    (obs : RuntimeObservation) {issue : RuntimeIssue}
    (h3 : issue.tag ≠ 3) (h4 : issue.tag ≠ 4) (h5 : issue.tag ≠ 5) :
    issue ∉ runtimeVersionIssues A obs ++ runtimeDigestIssues A obs ++
      runtimeEnvironmentIssues A obs := by
  intro hm
  simp only [List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · exact h3 (mem_runtimeVersionIssues_tag A obs hm)
  · exact h4 (mem_runtimeDigestIssues_tag A obs hm)
  · exact h5 (mem_runtimeEnvironmentIssues_tag A obs hm)

end Architecture

namespace Architecture

theorem mem_runtimeStructuralIssues_unknownComponent (A : Architecture)
    (now maxAge : Nat) (requireProvenance : Bool) (obs : RuntimeObservation) (c : Id) :
    RuntimeIssue.unknownComponent c ∈ runtimeStructuralIssues A obs ↔
      ObsIssueSpec A now maxAge requireProvenance obs (.unknownComponent c) := by
  unfold ObsIssueSpec
  dsimp only
  by_cases hc : obs.component ∈ A.components
  · by_cases hu : obs.unit ∈ A.deploymentUnits
    · by_cases hp : PlacedSpec A obs
      · rw [runtimeStructuralIssues_of_placed A obs hc hu hp]
        have hnm := not_mem_structural_tail_of_tag_ne A obs
          (issue := .unknownComponent c)
          (by simp [RuntimeIssue.tag]) (by simp [RuntimeIssue.tag])
          (by simp [RuntimeIssue.tag])
        constructor
        · intro hm; exfalso; exact hnm hm
        · intro h; exact absurd hc h.1
      · rw [runtimeStructuralIssues_of_unplaced A obs hc hu hp]
        simp [hc]
    · rw [runtimeStructuralIssues_of_unknownUnit A obs hc hu]
      simp [hc]
  · rw [runtimeStructuralIssues_of_unknownComponent A obs hc]
    simp [hc]

theorem mem_runtimeStructuralIssues_unknownUnit (A : Architecture)
    (now maxAge : Nat) (requireProvenance : Bool) (obs : RuntimeObservation) (u : Id) :
    RuntimeIssue.unknownUnit u ∈ runtimeStructuralIssues A obs ↔
      ObsIssueSpec A now maxAge requireProvenance obs (.unknownUnit u) := by
  unfold ObsIssueSpec
  dsimp only
  by_cases hc : obs.component ∈ A.components
  · by_cases hu : obs.unit ∈ A.deploymentUnits
    · by_cases hp : PlacedSpec A obs
      · rw [runtimeStructuralIssues_of_placed A obs hc hu hp]
        have hnm := not_mem_structural_tail_of_tag_ne A obs
          (issue := .unknownUnit u)
          (by simp [RuntimeIssue.tag]) (by simp [RuntimeIssue.tag])
          (by simp [RuntimeIssue.tag])
        constructor
        · intro hm; exfalso; exact hnm hm
        · intro h; exact absurd hu h.2.1
      · rw [runtimeStructuralIssues_of_unplaced A obs hc hu hp]
        simp [hu]
    · rw [runtimeStructuralIssues_of_unknownUnit A obs hc hu]
      simp [hc, hu]
  · rw [runtimeStructuralIssues_of_unknownComponent A obs hc]
    simp [hc]

theorem mem_runtimeStructuralIssues_unplaced (A : Architecture)
    (now maxAge : Nat) (requireProvenance : Bool) (obs : RuntimeObservation)
    (c u : Id) :
    RuntimeIssue.unplacedObservation c u ∈ runtimeStructuralIssues A obs ↔
      ObsIssueSpec A now maxAge requireProvenance obs (.unplacedObservation c u) := by
  unfold ObsIssueSpec
  dsimp only
  by_cases hc : obs.component ∈ A.components
  · by_cases hu : obs.unit ∈ A.deploymentUnits
    · by_cases hp : PlacedSpec A obs
      · rw [runtimeStructuralIssues_of_placed A obs hc hu hp]
        have hnm := not_mem_structural_tail_of_tag_ne A obs
          (issue := .unplacedObservation c u)
          (by simp [RuntimeIssue.tag]) (by simp [RuntimeIssue.tag])
          (by simp [RuntimeIssue.tag])
        constructor
        · intro hm; exfalso; exact hnm hm
        · intro h; exact absurd hp h.2.2.1
      · rw [runtimeStructuralIssues_of_unplaced A obs hc hu hp]
        simp [hc, hu, hp]
    · rw [runtimeStructuralIssues_of_unknownUnit A obs hc hu]
      simp [hu]
  · rw [runtimeStructuralIssues_of_unknownComponent A obs hc]
    simp [hc]

end Architecture

namespace Architecture

theorem mem_runtimeVersionIssues_versionMismatch (A : Architecture)
    (obs : RuntimeObservation) (c : Id) (expected actual : Nat) :
    RuntimeIssue.versionMismatch c expected actual ∈ runtimeVersionIssues A obs ↔
      c = obs.component ∧ expected = expectedArtifactVersion A obs.component ∧
        actual = obs.artifactVersion ∧
          obs.artifactVersion ≠ expectedArtifactVersion A obs.component := by
  unfold runtimeVersionIssues
  by_cases h : obs.artifactVersion = expectedArtifactVersion A obs.component
  · simp [h]
  · have hne : (obs.artifactVersion != expectedArtifactVersion A obs.component) = true := by
      simpa [bne_iff_ne] using h
    rw [ite_eq_left hne]
    simp [h, RuntimeIssue.versionMismatch.injEq]

theorem mem_runtimeDigestIssues_digestMismatch (A : Architecture)
    (obs : RuntimeObservation) (c : Id) (expected actual : String) :
    RuntimeIssue.digestMismatch c expected actual ∈ runtimeDigestIssues A obs ↔
      c = obs.component ∧
        expectedArtifactDigest A obs.component = some expected ∧
          ((obs.digest = some actual ∧ expected ≠ actual) ∨
            (obs.digest = none ∧ actual = "")) := by
  unfold runtimeDigestIssues
  cases h : expectedArtifactDigest A obs.component with
  | none =>
      simp [h]
  | some e =>
      cases hd : obs.digest with
      | none =>
          simp [h, hd, RuntimeIssue.digestMismatch.injEq, eq_comm]
      | some d =>
          by_cases heq : (e == d) = true
          · have hed : e = d := beq_iff_eq.mp heq
            simp [h, hd, heq, hed, RuntimeIssue.digestMismatch.injEq, eq_comm]
            grind
          · have hne : e ≠ d := by
              intro he; apply heq; simpa [he]
            simp [h, hd, heq, hne, RuntimeIssue.digestMismatch.injEq, eq_comm]
            grind

theorem mem_runtimeEnvironmentIssues_environmentMismatch (A : Architecture)
    (obs : RuntimeObservation) (c unit expected actual : Id) :
    RuntimeIssue.environmentMismatch c unit expected actual ∈
        runtimeEnvironmentIssues A obs ↔
      c = obs.component ∧ unit = obs.unit ∧
        obs.environment = some actual ∧
          declaredEnvironmentOfUnit A obs.unit = some expected ∧
            expected ≠ actual := by
  unfold runtimeEnvironmentIssues
  cases he : obs.environment with
  | none => simp [he]
  | some a =>
      cases hd : declaredEnvironmentOfUnit A obs.unit with
      | none => simp [he, hd]
      | some e =>
          by_cases hc : (a == e) = true
          · have hae : a = e := beq_iff_eq.mp hc
            simp [he, hd, hc, hae,
              RuntimeIssue.environmentMismatch.injEq, eq_comm]
            grind
          · have hae : a ≠ e := by
              intro h; apply hc; simpa [h]
            simp [he, hd, hc, hae,
              RuntimeIssue.environmentMismatch.injEq, eq_comm]
            grind

end Architecture

namespace Architecture

theorem mem_runtimeSourceIssues_missingObservationSource (obs : RuntimeObservation)
    (c unit : Id) :
    RuntimeIssue.missingObservationSource c unit ∈ runtimeSourceIssues obs ↔
      obs.source = none ∧ c = obs.component ∧ unit = obs.unit := by
  unfold runtimeSourceIssues
  cases obs.source <;>
    simp [RuntimeIssue.missingObservationSource.injEq, eq_comm]

theorem mem_runtimeTimestampIssues_missingObservationTimestamp
    (now maxAge : Nat) (obs : RuntimeObservation) (c unit : Id) :
    RuntimeIssue.missingObservationTimestamp c unit ∈
        runtimeTimestampIssues now maxAge obs ↔
      obs.collectedAt = none ∧ c = obs.component ∧ unit = obs.unit := by
  unfold runtimeTimestampIssues
  cases ht : obs.collectedAt with
  | none =>
      simp [RuntimeIssue.missingObservationTimestamp.injEq, eq_comm]
  | some t =>
      by_cases hf : t > now
      · simp [hf]
      · by_cases hs : now > t + maxAge
        · simp [hf, hs]
        · simp [hf, hs]

theorem mem_runtimeTimestampIssues_futureObservation
    (now maxAge : Nat) (obs : RuntimeObservation) (c unit : Id) (time : Nat) :
    RuntimeIssue.futureObservation c unit time ∈
        runtimeTimestampIssues now maxAge obs ↔
      obs.collectedAt = some time ∧ time > now ∧
        c = obs.component ∧ unit = obs.unit := by
  unfold runtimeTimestampIssues
  cases ht : obs.collectedAt with
  | none => simp
  | some t =>
      by_cases hf : t > now
      · simp [hf, RuntimeIssue.futureObservation.injEq, eq_comm]
        grind
      · by_cases hs : now > t + maxAge
        · simp [hf, hs]
          grind
        · simp [hf, hs]
          grind

theorem mem_runtimeTimestampIssues_staleObservation
    (now maxAge : Nat) (obs : RuntimeObservation)
    (c unit : Id) (age maxA : Nat) :
    RuntimeIssue.staleObservation c unit age maxA ∈
        runtimeTimestampIssues now maxAge obs ↔
      ∃ t, obs.collectedAt = some t ∧ t ≤ now ∧ now > t + maxAge ∧
        c = obs.component ∧ unit = obs.unit ∧
          age = now - t ∧ maxA = maxAge := by
  unfold runtimeTimestampIssues
  cases ht : obs.collectedAt with
  | none => simp
  | some t =>
      by_cases hf : t > now
      · simp [hf]
        grind
      · by_cases hs : now > t + maxAge
        · simp [hf, hs, RuntimeIssue.staleObservation.injEq, eq_comm]
          intro _ _ _ _; omega
        · simp [hf, hs]

end Architecture

namespace Architecture

theorem mem_runtimeStructuralIssues_versionMismatch (A : Architecture)
    (now maxAge : Nat) (requireProvenance : Bool) (obs : RuntimeObservation)
    (c : Id) (expected actual : Nat) :
    RuntimeIssue.versionMismatch c expected actual ∈ runtimeStructuralIssues A obs ↔
      ObsIssueSpec A now maxAge requireProvenance obs
        (.versionMismatch c expected actual) := by
  unfold ObsIssueSpec
  dsimp only
  by_cases hc : obs.component ∈ A.components
  · by_cases hu : obs.unit ∈ A.deploymentUnits
    · by_cases hp : PlacedSpec A obs
      · rw [runtimeStructuralIssues_of_placed A obs hc hu hp]
        simp only [List.mem_append]
        constructor
        · intro hm
          rcases hm with (hm | hm) | hm
          · have hv := (mem_runtimeVersionIssues_versionMismatch A obs c expected actual).1 hm
            rcases hv with ⟨rfl, he, ha, hne⟩
            refine ⟨hc, hu, hp, rfl, expectedArtifactVersion A obs.component,
              ?_, he, ha, hne⟩
            exact (expectedArtifactVersion_eq_iff A obs.component _).1 rfl
          · have ht := mem_runtimeDigestIssues_tag A obs hm
            simp [RuntimeIssue.tag] at ht
          · have ht := mem_runtimeEnvironmentIssues_tag A obs hm
            simp [RuntimeIssue.tag] at ht
        · rintro ⟨_, _, _, rfl, n, hn, he, ha, hne⟩
          have hvn : expectedArtifactVersion A obs.component = n :=
            (expectedArtifactVersion_eq_iff A obs.component n).2 hn
          have hver : RuntimeIssue.versionMismatch obs.component expected actual ∈
              runtimeVersionIssues A obs := by
            rw [mem_runtimeVersionIssues_versionMismatch]
            refine ⟨rfl, he.trans hvn.symm, ha, ?_⟩
            rwa [hvn]
          exact Or.inl (Or.inl hver)
      · rw [runtimeStructuralIssues_of_unplaced A obs hc hu hp]
        simp [hc, hu, hp]
    · rw [runtimeStructuralIssues_of_unknownUnit A obs hc hu]
      simp [hc, hu]
  · rw [runtimeStructuralIssues_of_unknownComponent A obs hc]
    simp [hc]

end Architecture

namespace Architecture

theorem digestIssueInner_iff (A : Architecture) (obs : RuntimeObservation)
    (expected actual : String) :
    (∃ exp, ExpectedArtifactDigestSpec A obs.component (some exp) ∧
      expected = exp ∧ actual = (match obs.digest with | some a => a | none => "") ∧
      (match obs.digest with | some a => a ≠ exp | none => True)) ↔
    (expectedArtifactDigest A obs.component = some expected ∧
      ((obs.digest = some actual ∧ expected ≠ actual) ∨
        (obs.digest = none ∧ actual = ""))) := by
  cases hd : obs.digest <;> cases he : expectedArtifactDigest A obs.component <;>
    grind [expectedArtifactDigest_eq_iff, ExpectedArtifactDigestSpec,
      FirstWhere, FirstMatch]

theorem mem_runtimeStructuralIssues_digestMismatch (A : Architecture)
    (now maxAge : Nat) (requireProvenance : Bool) (obs : RuntimeObservation)
    (c : Id) (expected actual : String) :
    RuntimeIssue.digestMismatch c expected actual ∈ runtimeStructuralIssues A obs ↔
      ObsIssueSpec A now maxAge requireProvenance obs
        (.digestMismatch c expected actual) := by
  unfold ObsIssueSpec
  dsimp only
  by_cases hc : obs.component ∈ A.components
  · by_cases hu : obs.unit ∈ A.deploymentUnits
    · by_cases hp : PlacedSpec A obs
      · rw [runtimeStructuralIssues_of_placed A obs hc hu hp]
        simp only [List.mem_append]
        constructor
        · intro hm
          rcases hm with (hm | hm) | hm
          · have ht := mem_runtimeVersionIssues_tag A obs hm
            simp [RuntimeIssue.tag] at ht
          · have hv := (mem_runtimeDigestIssues_digestMismatch A obs c expected actual).1 hm
            rcases hv with ⟨rfl, hExp, hcond⟩
            refine ⟨hc, hu, hp, rfl, ?_⟩
            rw [digestIssueInner_iff]
            exact ⟨hExp, hcond⟩
          · have ht := mem_runtimeEnvironmentIssues_tag A obs hm
            simp [RuntimeIssue.tag] at ht
        · rintro ⟨_, _, _, rfl, hinner⟩
          have hExp := (digestIssueInner_iff A obs expected actual).1 hinner
          have hmem := (mem_runtimeDigestIssues_digestMismatch A obs
            obs.component expected actual).2 ⟨rfl, hExp⟩
          simp [List.mem_append, hmem]
      · rw [runtimeStructuralIssues_of_unplaced A obs hc hu hp]
        simp [hc, hu, hp]
    · rw [runtimeStructuralIssues_of_unknownUnit A obs hc hu]
      simp [hc, hu]
  · rw [runtimeStructuralIssues_of_unknownComponent A obs hc]
    simp [hc]

end Architecture

namespace Architecture

theorem mem_runtimeStructuralIssues_environmentMismatch (A : Architecture)
    (now maxAge : Nat) (requireProvenance : Bool) (obs : RuntimeObservation)
    (c unit expected actual : Id) :
    RuntimeIssue.environmentMismatch c unit expected actual ∈
        runtimeStructuralIssues A obs ↔
      ObsIssueSpec A now maxAge requireProvenance obs
        (.environmentMismatch c unit expected actual) := by
  unfold ObsIssueSpec
  dsimp only
  by_cases hc : obs.component ∈ A.components
  · by_cases hu : obs.unit ∈ A.deploymentUnits
    · by_cases hp : PlacedSpec A obs
      · rw [runtimeStructuralIssues_of_placed A obs hc hu hp]
        simp only [List.mem_append]
        constructor
        · intro hm
          rcases hm with (hm | hm) | hm
          · have ht := mem_runtimeVersionIssues_tag A obs hm
            simp [RuntimeIssue.tag] at ht
          · have ht := mem_runtimeDigestIssues_tag A obs hm
            simp [RuntimeIssue.tag] at ht
          · have hv := (mem_runtimeEnvironmentIssues_environmentMismatch A obs
              c unit expected actual).1 hm
            rcases hv with ⟨rfl, rfl, hEnv, hDecl, hNe⟩
            refine ⟨hc, hu, hp, rfl, rfl, hEnv, ?_, hNe⟩
            exact (declaredEnvironmentOfUnit_eq_iff A obs.unit (some expected)).1 hDecl
        · rintro ⟨_, _, _, rfl, rfl, hEnv, hDecl, hNe⟩
          have hDeclEq :=
            (declaredEnvironmentOfUnit_eq_iff A obs.unit (some expected)).2 hDecl
          have hmem := (mem_runtimeEnvironmentIssues_environmentMismatch A obs
            obs.component obs.unit expected actual).2
            ⟨rfl, rfl, hEnv, hDeclEq, hNe⟩
          simp [List.mem_append, hmem]
      · rw [runtimeStructuralIssues_of_unplaced A obs hc hu hp]
        simp [hc, hu, hp]
    · rw [runtimeStructuralIssues_of_unknownUnit A obs hc hu]
      simp [hc, hu]
  · rw [runtimeStructuralIssues_of_unknownComponent A obs hc]
    simp [hc]

end Architecture

namespace Architecture

theorem mem_runtimeProvenanceIssues_missingObservationSource
    (A : Architecture) (now maxAge : Nat) (requireProvenance : Bool)
    (obs : RuntimeObservation) (c unit : Id) :
    RuntimeIssue.missingObservationSource c unit ∈
        runtimeProvenanceIssues now maxAge requireProvenance obs ↔
      ObsIssueSpec A now maxAge requireProvenance obs
        (.missingObservationSource c unit) := by
  unfold ObsIssueSpec
  dsimp only
  cases requireProvenance with
  | false =>
      rw [runtimeProvenanceIssues_of_false now maxAge false obs rfl]
      simp
  | true =>
      rw [runtimeProvenanceIssues_of_true now maxAge true obs rfl]
      simp only [List.mem_append]
      constructor
      · intro hm
        rcases hm with hm | hm
        · have hv := (mem_runtimeSourceIssues_missingObservationSource obs c unit).1 hm
          rcases hv with ⟨hsrc, rfl, rfl⟩
          exact ⟨trivial, hsrc, rfl, rfl⟩
        · rcases mem_runtimeTimestampIssues_tag now maxAge obs hm with h11 | h12 | h13 <;>
            simp [RuntimeIssue.tag] at *
      · rintro ⟨_, hsrc, rfl, rfl⟩
        have hmem := (mem_runtimeSourceIssues_missingObservationSource obs
          obs.component obs.unit).2 ⟨hsrc, rfl, rfl⟩
        simp [List.mem_append, hmem]

theorem mem_runtimeProvenanceIssues_missingObservationTimestamp
    (A : Architecture) (now maxAge : Nat) (requireProvenance : Bool)
    (obs : RuntimeObservation) (c unit : Id) :
    RuntimeIssue.missingObservationTimestamp c unit ∈
        runtimeProvenanceIssues now maxAge requireProvenance obs ↔
      ObsIssueSpec A now maxAge requireProvenance obs
        (.missingObservationTimestamp c unit) := by
  unfold ObsIssueSpec
  dsimp only
  cases requireProvenance with
  | false =>
      rw [runtimeProvenanceIssues_of_false now maxAge false obs rfl]
      simp
  | true =>
      rw [runtimeProvenanceIssues_of_true now maxAge true obs rfl]
      simp only [List.mem_append]
      constructor
      · intro hm
        rcases hm with hm | hm
        · have ht := mem_runtimeSourceIssues_tag obs hm
          simp [RuntimeIssue.tag] at ht
        · have hv := (mem_runtimeTimestampIssues_missingObservationTimestamp
            now maxAge obs c unit).1 hm
          rcases hv with ⟨hcol, rfl, rfl⟩
          exact ⟨trivial, hcol, rfl, rfl⟩
      · rintro ⟨_, hcol, rfl, rfl⟩
        have hmem := (mem_runtimeTimestampIssues_missingObservationTimestamp
          now maxAge obs obs.component obs.unit).2 ⟨hcol, rfl, rfl⟩
        simp [List.mem_append, hmem]

theorem mem_runtimeProvenanceIssues_futureObservation
    (A : Architecture) (now maxAge : Nat) (requireProvenance : Bool)
    (obs : RuntimeObservation) (c unit : Id) (time : Nat) :
    RuntimeIssue.futureObservation c unit time ∈
        runtimeProvenanceIssues now maxAge requireProvenance obs ↔
      ObsIssueSpec A now maxAge requireProvenance obs
        (.futureObservation c unit time) := by
  unfold ObsIssueSpec
  dsimp only
  cases requireProvenance with
  | false =>
      rw [runtimeProvenanceIssues_of_false now maxAge false obs rfl]
      simp
  | true =>
      rw [runtimeProvenanceIssues_of_true now maxAge true obs rfl]
      simp only [List.mem_append]
      constructor
      · intro hm
        rcases hm with hm | hm
        · have ht := mem_runtimeSourceIssues_tag obs hm
          simp [RuntimeIssue.tag] at ht
        · have hv := (mem_runtimeTimestampIssues_futureObservation
            now maxAge obs c unit time).1 hm
          rcases hv with ⟨hcol, hgt, rfl, rfl⟩
          exact ⟨trivial, hcol, hgt, rfl, rfl⟩
      · rintro ⟨_, hcol, hgt, rfl, rfl⟩
        have hmem := (mem_runtimeTimestampIssues_futureObservation
          now maxAge obs obs.component obs.unit time).2 ⟨hcol, hgt, rfl, rfl⟩
        simp [List.mem_append, hmem]

theorem mem_runtimeProvenanceIssues_staleObservation
    (A : Architecture) (now maxAge : Nat) (requireProvenance : Bool)
    (obs : RuntimeObservation) (c unit : Id) (age maxA : Nat) :
    RuntimeIssue.staleObservation c unit age maxA ∈
        runtimeProvenanceIssues now maxAge requireProvenance obs ↔
      ObsIssueSpec A now maxAge requireProvenance obs
        (.staleObservation c unit age maxA) := by
  unfold ObsIssueSpec
  dsimp only
  cases requireProvenance with
  | false =>
      rw [runtimeProvenanceIssues_of_false now maxAge false obs rfl]
      simp
  | true =>
      rw [runtimeProvenanceIssues_of_true now maxAge true obs rfl]
      simp only [List.mem_append]
      constructor
      · intro hm
        rcases hm with hm | hm
        · have ht := mem_runtimeSourceIssues_tag obs hm
          simp [RuntimeIssue.tag] at ht
        · have hv := (mem_runtimeTimestampIssues_staleObservation
            now maxAge obs c unit age maxA).1 hm
          rcases hv with ⟨t, hcol, hle, hgt, rfl, rfl, hage, hmax⟩
          exact ⟨trivial, t, hcol, hle, hgt, rfl, rfl, hage, hmax⟩
      · rintro ⟨_, t, hcol, hle, hgt, rfl, rfl, hage, hmax⟩
        have hmem := (mem_runtimeTimestampIssues_staleObservation
          now maxAge obs obs.component obs.unit age maxA).2
          ⟨t, hcol, hle, hgt, rfl, rfl, hage, hmax⟩
        simp [List.mem_append, hmem]

end Architecture

namespace Architecture

theorem mem_runtimeIssueForObservation_iff (A : Architecture)
    (now maxAge : Nat) (requireProvenance : Bool)
    (obs : RuntimeObservation) (issue : RuntimeIssue) :
    issue ∈ runtimeIssueForObservation A now maxAge requireProvenance obs ↔
      ObsIssueSpec A now maxAge requireProvenance obs issue := by
  rw [runtimeIssueForObservation, List.mem_append]
  cases issue with
  | unknownComponent c =>
      rw [mem_runtimeStructuralIssues_unknownComponent A now maxAge requireProvenance obs c]
      have hp : RuntimeIssue.unknownComponent c ∉
          runtimeProvenanceIssues now maxAge requireProvenance obs :=
        not_mem_runtimeProvenanceIssues_of_tag_lt now maxAge requireProvenance obs
          (by simp [RuntimeIssue.tag])
      simp [hp]
  | unknownUnit u =>
      rw [mem_runtimeStructuralIssues_unknownUnit A now maxAge requireProvenance obs u]
      have hp : RuntimeIssue.unknownUnit u ∉
          runtimeProvenanceIssues now maxAge requireProvenance obs :=
        not_mem_runtimeProvenanceIssues_of_tag_lt now maxAge requireProvenance obs
          (by simp [RuntimeIssue.tag])
      simp [hp]
  | unplacedObservation c u =>
      rw [mem_runtimeStructuralIssues_unplaced A now maxAge requireProvenance obs c u]
      have hp : RuntimeIssue.unplacedObservation c u ∉
          runtimeProvenanceIssues now maxAge requireProvenance obs :=
        not_mem_runtimeProvenanceIssues_of_tag_lt now maxAge requireProvenance obs
          (by simp [RuntimeIssue.tag])
      simp [hp]
  | versionMismatch c expected actual =>
      rw [mem_runtimeStructuralIssues_versionMismatch A now maxAge requireProvenance obs c expected actual]
      have hp : RuntimeIssue.versionMismatch c expected actual ∉
          runtimeProvenanceIssues now maxAge requireProvenance obs :=
        not_mem_runtimeProvenanceIssues_of_tag_lt now maxAge requireProvenance obs
          (by simp [RuntimeIssue.tag])
      simp [hp]
  | digestMismatch c expected actual =>
      rw [mem_runtimeStructuralIssues_digestMismatch A now maxAge requireProvenance obs c expected actual]
      have hp : RuntimeIssue.digestMismatch c expected actual ∉
          runtimeProvenanceIssues now maxAge requireProvenance obs :=
        not_mem_runtimeProvenanceIssues_of_tag_lt now maxAge requireProvenance obs
          (by simp [RuntimeIssue.tag])
      simp [hp]
  | environmentMismatch c unit expected actual =>
      rw [mem_runtimeStructuralIssues_environmentMismatch A now maxAge requireProvenance obs c unit expected actual]
      have hp : RuntimeIssue.environmentMismatch c unit expected actual ∉
          runtimeProvenanceIssues now maxAge requireProvenance obs :=
        not_mem_runtimeProvenanceIssues_of_tag_lt now maxAge requireProvenance obs
          (by simp [RuntimeIssue.tag])
      simp [hp]
  | missingPlacement c u =>
      have hs : RuntimeIssue.missingPlacement c u ∉ runtimeStructuralIssues A obs :=
        not_mem_runtimeStructuralIssues_of_tag_gt A obs (by simp [RuntimeIssue.tag])
      have hp : RuntimeIssue.missingPlacement c u ∉
          runtimeProvenanceIssues now maxAge requireProvenance obs :=
        not_mem_runtimeProvenanceIssues_of_tag_lt now maxAge requireProvenance obs
          (by simp [RuntimeIssue.tag])
      unfold ObsIssueSpec
      dsimp only
      simp [hs, hp]
  | missingComponent c =>
      have hs : RuntimeIssue.missingComponent c ∉ runtimeStructuralIssues A obs :=
        not_mem_runtimeStructuralIssues_of_tag_gt A obs (by simp [RuntimeIssue.tag])
      have hp : RuntimeIssue.missingComponent c ∉
          runtimeProvenanceIssues now maxAge requireProvenance obs :=
        not_mem_runtimeProvenanceIssues_of_tag_lt now maxAge requireProvenance obs
          (by simp [RuntimeIssue.tag])
      unfold ObsIssueSpec
      dsimp only
      simp [hs, hp]
  | duplicateObservation c u =>
      have hs : RuntimeIssue.duplicateObservation c u ∉ runtimeStructuralIssues A obs :=
        not_mem_runtimeStructuralIssues_of_tag_gt A obs (by simp [RuntimeIssue.tag])
      have hp : RuntimeIssue.duplicateObservation c u ∉
          runtimeProvenanceIssues now maxAge requireProvenance obs :=
        not_mem_runtimeProvenanceIssues_of_tag_lt now maxAge requireProvenance obs
          (by simp [RuntimeIssue.tag])
      unfold ObsIssueSpec
      dsimp only
      simp [hs, hp]
  | conflictingObservation c u =>
      have hs : RuntimeIssue.conflictingObservation c u ∉ runtimeStructuralIssues A obs :=
        not_mem_runtimeStructuralIssues_of_tag_gt A obs (by simp [RuntimeIssue.tag])
      have hp : RuntimeIssue.conflictingObservation c u ∉
          runtimeProvenanceIssues now maxAge requireProvenance obs :=
        not_mem_runtimeProvenanceIssues_of_tag_lt now maxAge requireProvenance obs
          (by simp [RuntimeIssue.tag])
      unfold ObsIssueSpec
      dsimp only
      simp [hs, hp]
  | missingObservationSource c unit =>
      rw [mem_runtimeProvenanceIssues_missingObservationSource A now maxAge requireProvenance obs c unit]
      have hs : RuntimeIssue.missingObservationSource c unit ∉ runtimeStructuralIssues A obs :=
        not_mem_runtimeStructuralIssues_of_tag_gt A obs (by simp [RuntimeIssue.tag])
      simp [hs]
  | missingObservationTimestamp c unit =>
      rw [mem_runtimeProvenanceIssues_missingObservationTimestamp A now maxAge requireProvenance obs c unit]
      have hs : RuntimeIssue.missingObservationTimestamp c unit ∉ runtimeStructuralIssues A obs :=
        not_mem_runtimeStructuralIssues_of_tag_gt A obs (by simp [RuntimeIssue.tag])
      simp [hs]
  | futureObservation c unit time =>
      rw [mem_runtimeProvenanceIssues_futureObservation A now maxAge requireProvenance obs c unit time]
      have hs : RuntimeIssue.futureObservation c unit time ∉ runtimeStructuralIssues A obs :=
        not_mem_runtimeStructuralIssues_of_tag_gt A obs (by simp [RuntimeIssue.tag])
      simp [hs]
  | staleObservation c unit age maxA =>
      rw [mem_runtimeProvenanceIssues_staleObservation A now maxAge requireProvenance obs c unit age maxA]
      have hs : RuntimeIssue.staleObservation c unit age maxA ∉ runtimeStructuralIssues A obs :=
        not_mem_runtimeStructuralIssues_of_tag_gt A obs (by simp [RuntimeIssue.tag])
      simp [hs]

end Architecture

namespace Architecture

theorem samePair_filter_eq (observations : List RuntimeObservation) (c u : Id) :
    observations.filter (fun o => samePair (c, u) o) =
      observations.filter (fun o => o.component == c && o.unit == u) := by
  apply List.filter_congr
  intro o _
  rw [Bool.eq_iff_iff]
  simp only [samePair, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩

theorem countP_samePair_eq_length (observations : List RuntimeObservation) (c u : Id) :
    observations.countP (samePair (c, u)) =
      (observations.filter (fun o => o.component == c && o.unit == u)).length := by
  rw [List.countP_eq_length_filter, samePair_filter_eq]

theorem mem_runtimeObservationIssues_iff (A : Architecture)
    (now maxAge : Nat) (requireProvenance : Bool)
    (observations : List RuntimeObservation) (issue : RuntimeIssue) :
    issue ∈ runtimeObservationIssues A now maxAge requireProvenance observations ↔
      ∃ obs ∈ observations, ObsIssueSpec A now maxAge requireProvenance obs issue := by
  unfold runtimeObservationIssues
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨obs, hobs, hmem⟩
    exact ⟨obs, hobs, (mem_runtimeIssueForObservation_iff A now maxAge requireProvenance obs issue).1 hmem⟩
  · rintro ⟨obs, hobs, hspec⟩
    exact ⟨obs, hobs, (mem_runtimeIssueForObservation_iff A now maxAge requireProvenance obs issue).2 hspec⟩

end Architecture

namespace Architecture

theorem mem_runtimeDuplicateIssues_duplicateObservation
    (observations : List RuntimeObservation) (c u : Id) :
    RuntimeIssue.duplicateObservation c u ∈ runtimeDuplicateIssues observations ↔
      PairCountSpec observations c u := by
  unfold runtimeDuplicateIssues PairCountSpec
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨pc, pu⟩, hp, hsome⟩
    simp only [List.mem_eraseDups, List.mem_map, observationPair,
      Prod.mk.injEq] at hp
    rcases hp with ⟨obs, hobs, rfl, rfl⟩
    by_cases hcnt : observations.countP (samePair (obs.component, obs.unit)) > 1
    · simp only [hcnt, if_pos, Option.some.injEq,
        RuntimeIssue.duplicateObservation.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      rwa [← countP_samePair_eq_length]
    · simp [hcnt] at hsome
  · intro hpc
    have hpos : 0 < (observations.filter (fun o =>
        o.component == c && o.unit == u)).length := by
      omega
    rcases List.exists_mem_of_length_pos hpos with ⟨obs, hobsMem⟩
    rw [List.mem_filter] at hobsMem
    rcases hobsMem with ⟨hobs, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hmapMem : (obs.component, obs.unit) ∈
        (observations.map observationPair).eraseDups := by
      rw [List.mem_eraseDups, List.mem_map]
      exact ⟨obs, hobs, rfl⟩
    refine ⟨(obs.component, obs.unit), hmapMem, ?_⟩
    have hcnt : observations.countP (samePair (obs.component, obs.unit)) > 1 := by
      rwa [countP_samePair_eq_length, hcond.1, hcond.2]
    rw [if_pos hcnt]
    simp only [Option.some.injEq, RuntimeIssue.duplicateObservation.injEq]
    exact hcond

end Architecture

namespace Architecture

theorem observationPairHasConflict_iff (observations : List RuntimeObservation)
    (c u : Id) :
    observationPairHasConflict observations (c, u) = true ↔
      let matching := observations.filter (fun o => o.component == c && o.unit == u)
      (matching.map RuntimeObservation.artifactVersion).eraseDups.length > 1 ∨
        (matching.map RuntimeObservation.digest).eraseDups.length > 1 := by
  unfold observationPairHasConflict
  rw [samePair_filter_eq]
  simp only [Bool.or_eq_true, decide_eq_true_eq]

theorem mem_runtimeConflictIssues_conflictingObservation
    (observations : List RuntimeObservation) (c u : Id) :
    RuntimeIssue.conflictingObservation c u ∈ runtimeConflictIssues observations ↔
      PairConflictSpec observations c u := by
  unfold runtimeConflictIssues PairConflictSpec
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨pc, pu⟩, hp, hsome⟩
    simp only [List.mem_eraseDups, List.mem_map, observationPair,
      Prod.mk.injEq] at hp
    rcases hp with ⟨obs, hobs, rfl, rfl⟩
    by_cases hcnt : observations.countP (samePair (obs.component, obs.unit)) > 1
    · by_cases hconf : observationPairHasConflict observations
          (obs.component, obs.unit) = true
      · simp [hcnt, hconf] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        constructor
        · unfold PairCountSpec
          rwa [← countP_samePair_eq_length]
        · have := (observationPairHasConflict_iff observations
            obs.component obs.unit).1 hconf
          simpa using this
      · simp [hconf] at hsome
    · simp [hcnt] at hsome
  · rintro ⟨hpc, hconf⟩
    unfold PairCountSpec at hpc
    have hpos : 0 < (observations.filter (fun o =>
        o.component == c && o.unit == u)).length := by
      omega
    rcases List.exists_mem_of_length_pos hpos with ⟨obs, hobsMem⟩
    rw [List.mem_filter] at hobsMem
    rcases hobsMem with ⟨hobs, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hmapMem : (obs.component, obs.unit) ∈
        (observations.map observationPair).eraseDups := by
      rw [List.mem_eraseDups, List.mem_map]
      exact ⟨obs, hobs, rfl⟩
    refine ⟨(obs.component, obs.unit), hmapMem, ?_⟩
    have hcnt : observations.countP (samePair (obs.component, obs.unit)) > 1 := by
      rwa [countP_samePair_eq_length, hcond.1, hcond.2]
    have hconf' : observationPairHasConflict observations (obs.component, obs.unit) = true := by
      rw [observationPairHasConflict_iff]
      simpa [hcond.1, hcond.2] using hconf
    simp [hcnt, hconf']
    -- remaining equality of constructors with hcond
    exact hcond

end Architecture

namespace Architecture

theorem any_samePair_false_iff (observations : List RuntimeObservation) (c u : Id) :
    observations.any (samePair (c, u)) = false ↔
      ¬ ∃ obs ∈ observations, obs.component = c ∧ obs.unit = u := by
  constructor
  · intro h
    rintro ⟨obs, hobs, hc, hu⟩
    have htrue : observations.any (samePair (c, u)) = true := by
      rw [List.any_eq_true]
      refine ⟨obs, hobs, ?_⟩
      simp [samePair, hc, hu]
    rw [htrue] at h
    cases h
  · intro h
    cases hany : observations.any (samePair (c, u)) with
    | false => rfl
    | true =>
        exfalso
        rw [List.any_eq_true] at hany
        rcases hany with ⟨obs, hobs, hbeq⟩
        simp only [samePair, Bool.and_eq_true, beq_iff_eq] at hbeq
        exact h ⟨obs, hobs, hbeq.1.symm, hbeq.2.symm⟩

theorem mem_runtimeMissingPlacementIssues_iff (A : Architecture)
    (observations : List RuntimeObservation) (c u : Id) :
    RuntimeIssue.missingPlacement c u ∈ runtimeMissingPlacementIssues A observations ↔
      MissingPlacementSpec A observations c u := by
  unfold runtimeMissingPlacementIssues MissingPlacementSpec
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hsome⟩
    rw [List.mem_eraseDups] at hp
    have hanyFalse : observations.any (samePair (p.component, p.unit)) = false := by
      cases hval : observations.any (samePair (p.component, p.unit)) with
      | false => rfl
      | true =>
          simp [hval] at hsome
    simp only [hanyFalse, Bool.false_eq_true, ite_false, Option.some.injEq,
      RuntimeIssue.missingPlacement.injEq] at hsome
    rcases hsome with ⟨rfl, rfl⟩
    refine ⟨⟨p, hp, rfl, rfl⟩, ?_⟩
    exact (any_samePair_false_iff observations p.component p.unit).1 hanyFalse
  · rintro ⟨⟨p, hp, hcomp, hunit⟩, hno⟩
    refine ⟨p, ?_, ?_⟩
    · rw [List.mem_eraseDups]
      exact hp
    · have hno' : ¬ ∃ obs ∈ observations,
          obs.component = p.component ∧ obs.unit = p.unit := by
        simpa [← hcomp, ← hunit] using hno
      have hanyFalse : observations.any (samePair (p.component, p.unit)) = false :=
        (any_samePair_false_iff observations p.component p.unit).2 hno'
      simp only [hanyFalse, Bool.false_eq_true, ite_false, Option.some.injEq,
        RuntimeIssue.missingPlacement.injEq]
      exact ⟨hcomp, hunit⟩

end Architecture

namespace Architecture

theorem any_observation_component_false_iff
    (observations : List RuntimeObservation) (c : Id) :
    observations.any (fun o => o.component == c) = false ↔
      ¬ ∃ obs ∈ observations, obs.component = c := by
  constructor
  · intro h
    rintro ⟨obs, hobs, hcomp⟩
    have htrue : observations.any (fun o => o.component == c) = true := by
      rw [List.any_eq_true]
      exact ⟨obs, hobs, by simp [hcomp]⟩
    rw [htrue] at h
    cases h
  · intro h
    cases hval : observations.any (fun o => o.component == c) with
    | false => rfl
    | true =>
        exfalso
        rw [List.any_eq_true] at hval
        rcases hval with ⟨obs, hobs, hbeq⟩
        simp only [beq_iff_eq] at hbeq
        exact h ⟨obs, hobs, hbeq⟩

theorem contains_placedComponents_false_iff (A : Architecture) (c : Id) :
    ((A.placements.map Placement.component).eraseDups.contains c) = false ↔
      ¬ ∃ p ∈ A.placements, p.component = c := by
  constructor
  · intro h
    rintro ⟨p, hp, hcomp⟩
    have htrue : ((A.placements.map Placement.component).eraseDups.contains c) = true := by
      rw [List.contains_iff_mem, List.mem_eraseDups, List.mem_map]
      exact ⟨p, hp, hcomp⟩
    rw [htrue] at h
    cases h
  · intro h
    cases hval : ((A.placements.map Placement.component).eraseDups.contains c) with
    | false => rfl
    | true =>
        exfalso
        rw [List.contains_iff_mem, List.mem_eraseDups, List.mem_map] at hval
        rcases hval with ⟨p, hp, hcomp⟩
        exact h ⟨p, hp, hcomp⟩

theorem mem_runtimeMissingComponentIssues_iff (A : Architecture)
    (observations : List RuntimeObservation) (c : Id) :
    RuntimeIssue.missingComponent c ∈ runtimeMissingComponentIssues A observations ↔
      MissingComponentSpec A observations c := by
  unfold runtimeMissingComponentIssues MissingComponentSpec
  dsimp only
  rw [List.mem_map]
  constructor
  · rintro ⟨c0, hfilter, hEq⟩
    rw [List.mem_filter] at hfilter
    rcases hfilter with ⟨hcmem, hcond⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    simp only [RuntimeIssue.missingComponent.injEq] at hEq
    subst hEq
    refine ⟨hcmem, ?_, ?_⟩
    · exact (any_observation_component_false_iff observations c0).1 hcond.1
    · exact (contains_placedComponents_false_iff A c0).1 hcond.2
  · rintro ⟨hcmem, hnoObs, hnoPlaced⟩
    refine ⟨c, ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨hcmem, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨(any_observation_component_false_iff observations c).2 hnoObs,
      (contains_placedComponents_false_iff A c).2 hnoPlaced⟩

end Architecture

namespace Architecture

theorem mem_runtimeObservationIssues_tag (A : Architecture)
    (now maxAge : Nat) (requireProvenance : Bool)
    (observations : List RuntimeObservation) {issue : RuntimeIssue}
    (h : issue ∈ runtimeObservationIssues A now maxAge requireProvenance observations) :
    issue.tag < 6 ∨ issue.tag > 9 := by
  rw [mem_runtimeObservationIssues_iff] at h
  rcases h with ⟨obs, hobs, hspec⟩
  cases issue <;> simp_all [ObsIssueSpec, RuntimeIssue.tag]

theorem mem_runtimeDuplicateIssues_tag (observations : List RuntimeObservation)
    {issue : RuntimeIssue} (h : issue ∈ runtimeDuplicateIssues observations) :
    issue.tag = 8 := by
  unfold runtimeDuplicateIssues at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨⟨pc, pu⟩, hp, hsome⟩
  by_cases hcnt : observations.countP (samePair (pc, pu)) > 1
  · simp only [hcnt, if_pos, Option.some.injEq] at hsome
    rw [← hsome]
    rfl
  · simp [hcnt] at hsome

theorem mem_runtimeConflictIssues_tag (observations : List RuntimeObservation)
    {issue : RuntimeIssue} (h : issue ∈ runtimeConflictIssues observations) :
    issue.tag = 9 := by
  unfold runtimeConflictIssues at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨⟨pc, pu⟩, hp, hsome⟩
  by_cases hcond : (decide (observations.countP (samePair (pc, pu)) > 1) &&
      observationPairHasConflict observations (pc, pu)) = true
  · simp only [hcond, if_pos, Option.some.injEq] at hsome
    rw [← hsome]
    rfl
  · simp [hcond] at hsome

theorem mem_runtimeMissingPlacementIssues_tag (A : Architecture)
    (observations : List RuntimeObservation) {issue : RuntimeIssue}
    (h : issue ∈ runtimeMissingPlacementIssues A observations) :
    issue.tag = 6 := by
  unfold runtimeMissingPlacementIssues at h
  rw [List.mem_filterMap] at h
  rcases h with ⟨p, hp, hsome⟩
  by_cases hany : observations.any (samePair (p.component, p.unit)) = true
  · simp [hany] at hsome
  · simp only [hany, Bool.false_eq_true, ite_false, Option.some.injEq] at hsome
    rw [← hsome]
    rfl

theorem mem_runtimeMissingComponentIssues_tag (A : Architecture)
    (observations : List RuntimeObservation) {issue : RuntimeIssue}
    (h : issue ∈ runtimeMissingComponentIssues A observations) :
    issue.tag = 7 := by
  unfold runtimeMissingComponentIssues at h
  rw [List.mem_map] at h
  rcases h with ⟨c, hc, hEq⟩
  rw [← hEq]
  rfl

end Architecture

namespace Architecture

theorem not_mem_runtimeObservationIssues_of_tag (A : Architecture)
    (now maxAge : Nat) (requireProvenance : Bool)
    (observations : List RuntimeObservation) {issue : RuntimeIssue}
    (h : ¬ (issue.tag < 6 ∨ issue.tag > 9)) :
    issue ∉ runtimeObservationIssues A now maxAge requireProvenance observations := by
  intro hm
  exact h (mem_runtimeObservationIssues_tag A now maxAge requireProvenance observations hm)

theorem not_mem_runtimeDuplicateIssues_of_tag_ne (observations : List RuntimeObservation)
    {issue : RuntimeIssue} (h : issue.tag ≠ 8) :
    issue ∉ runtimeDuplicateIssues observations := by
  intro hm
  exact h (mem_runtimeDuplicateIssues_tag observations hm)

theorem not_mem_runtimeConflictIssues_of_tag_ne (observations : List RuntimeObservation)
    {issue : RuntimeIssue} (h : issue.tag ≠ 9) :
    issue ∉ runtimeConflictIssues observations := by
  intro hm
  exact h (mem_runtimeConflictIssues_tag observations hm)

theorem not_mem_runtimeMissingPlacementIssues_of_tag_ne (A : Architecture)
    (observations : List RuntimeObservation) {issue : RuntimeIssue}
    (h : issue.tag ≠ 6) :
    issue ∉ runtimeMissingPlacementIssues A observations := by
  intro hm
  exact h (mem_runtimeMissingPlacementIssues_tag A observations hm)

theorem not_mem_runtimeMissingComponentIssues_of_tag_ne (A : Architecture)
    (observations : List RuntimeObservation) {issue : RuntimeIssue}
    (h : issue.tag ≠ 7) :
    issue ∉ runtimeMissingComponentIssues A observations := by
  intro hm
  exact h (mem_runtimeMissingComponentIssues_tag A observations hm)

theorem mem_runtimeIssuesFor_parts (A : Architecture)
    (now maxAge : Nat) (requireProvenance : Bool)
    (observations : List RuntimeObservation) (issue : RuntimeIssue) :
    issue ∈ runtimeIssuesFor A now maxAge requireProvenance observations ↔
      ((((issue ∈ runtimeObservationIssues A now maxAge requireProvenance observations ∨
          issue ∈ runtimeDuplicateIssues observations) ∨
          issue ∈ runtimeConflictIssues observations) ∨
          issue ∈ runtimeMissingPlacementIssues A observations) ∨
          issue ∈ runtimeMissingComponentIssues A observations) := by
  unfold runtimeIssuesFor
  simp only [List.mem_append]

end Architecture

namespace Architecture

theorem mem_runtimeIssuesFor_iff (A : Architecture)
    (now maxAge : Nat) (requireProvenance : Bool)
    (observations : List RuntimeObservation) (issue : RuntimeIssue) :
    issue ∈ runtimeIssuesFor A now maxAge requireProvenance observations ↔
      RuntimeIssueSpec A now maxAge requireProvenance observations issue := by
  rw [mem_runtimeIssuesFor_parts]
  cases issue with
  | unknownComponent c =>
      have hO := mem_runtimeObservationIssues_iff A now maxAge requireProvenance observations
        (.unknownComponent c)
      have hD := not_mem_runtimeDuplicateIssues_of_tag_ne observations
        (issue := .unknownComponent c) (by simp [RuntimeIssue.tag])
      have hC := not_mem_runtimeConflictIssues_of_tag_ne observations
        (issue := .unknownComponent c) (by simp [RuntimeIssue.tag])
      have hMP := not_mem_runtimeMissingPlacementIssues_of_tag_ne A observations
        (issue := .unknownComponent c) (by simp [RuntimeIssue.tag])
      have hMC := not_mem_runtimeMissingComponentIssues_of_tag_ne A observations
        (issue := .unknownComponent c) (by simp [RuntimeIssue.tag])
      simp [hO, hD, hC, hMP, hMC, RuntimeIssueSpec]
  | unknownUnit u =>
      have hO := mem_runtimeObservationIssues_iff A now maxAge requireProvenance observations
        (.unknownUnit u)
      have hD := not_mem_runtimeDuplicateIssues_of_tag_ne observations
        (issue := .unknownUnit u) (by simp [RuntimeIssue.tag])
      have hC := not_mem_runtimeConflictIssues_of_tag_ne observations
        (issue := .unknownUnit u) (by simp [RuntimeIssue.tag])
      have hMP := not_mem_runtimeMissingPlacementIssues_of_tag_ne A observations
        (issue := .unknownUnit u) (by simp [RuntimeIssue.tag])
      have hMC := not_mem_runtimeMissingComponentIssues_of_tag_ne A observations
        (issue := .unknownUnit u) (by simp [RuntimeIssue.tag])
      simp [hO, hD, hC, hMP, hMC, RuntimeIssueSpec]
  | unplacedObservation c u =>
      have hO := mem_runtimeObservationIssues_iff A now maxAge requireProvenance observations
        (.unplacedObservation c u)
      have hD := not_mem_runtimeDuplicateIssues_of_tag_ne observations
        (issue := .unplacedObservation c u) (by simp [RuntimeIssue.tag])
      have hC := not_mem_runtimeConflictIssues_of_tag_ne observations
        (issue := .unplacedObservation c u) (by simp [RuntimeIssue.tag])
      have hMP := not_mem_runtimeMissingPlacementIssues_of_tag_ne A observations
        (issue := .unplacedObservation c u) (by simp [RuntimeIssue.tag])
      have hMC := not_mem_runtimeMissingComponentIssues_of_tag_ne A observations
        (issue := .unplacedObservation c u) (by simp [RuntimeIssue.tag])
      simp [hO, hD, hC, hMP, hMC, RuntimeIssueSpec]
  | versionMismatch c expected actual =>
      have hO := mem_runtimeObservationIssues_iff A now maxAge requireProvenance observations
        (.versionMismatch c expected actual)
      have hD := not_mem_runtimeDuplicateIssues_of_tag_ne observations
        (issue := .versionMismatch c expected actual) (by simp [RuntimeIssue.tag])
      have hC := not_mem_runtimeConflictIssues_of_tag_ne observations
        (issue := .versionMismatch c expected actual) (by simp [RuntimeIssue.tag])
      have hMP := not_mem_runtimeMissingPlacementIssues_of_tag_ne A observations
        (issue := .versionMismatch c expected actual) (by simp [RuntimeIssue.tag])
      have hMC := not_mem_runtimeMissingComponentIssues_of_tag_ne A observations
        (issue := .versionMismatch c expected actual) (by simp [RuntimeIssue.tag])
      simp [hO, hD, hC, hMP, hMC, RuntimeIssueSpec]
  | digestMismatch c expected actual =>
      have hO := mem_runtimeObservationIssues_iff A now maxAge requireProvenance observations
        (.digestMismatch c expected actual)
      have hD := not_mem_runtimeDuplicateIssues_of_tag_ne observations
        (issue := .digestMismatch c expected actual) (by simp [RuntimeIssue.tag])
      have hC := not_mem_runtimeConflictIssues_of_tag_ne observations
        (issue := .digestMismatch c expected actual) (by simp [RuntimeIssue.tag])
      have hMP := not_mem_runtimeMissingPlacementIssues_of_tag_ne A observations
        (issue := .digestMismatch c expected actual) (by simp [RuntimeIssue.tag])
      have hMC := not_mem_runtimeMissingComponentIssues_of_tag_ne A observations
        (issue := .digestMismatch c expected actual) (by simp [RuntimeIssue.tag])
      simp [hO, hD, hC, hMP, hMC, RuntimeIssueSpec]
  | environmentMismatch c unit expected actual =>
      have hO := mem_runtimeObservationIssues_iff A now maxAge requireProvenance observations
        (.environmentMismatch c unit expected actual)
      have hD := not_mem_runtimeDuplicateIssues_of_tag_ne observations
        (issue := .environmentMismatch c unit expected actual) (by simp [RuntimeIssue.tag])
      have hC := not_mem_runtimeConflictIssues_of_tag_ne observations
        (issue := .environmentMismatch c unit expected actual) (by simp [RuntimeIssue.tag])
      have hMP := not_mem_runtimeMissingPlacementIssues_of_tag_ne A observations
        (issue := .environmentMismatch c unit expected actual) (by simp [RuntimeIssue.tag])
      have hMC := not_mem_runtimeMissingComponentIssues_of_tag_ne A observations
        (issue := .environmentMismatch c unit expected actual) (by simp [RuntimeIssue.tag])
      simp [hO, hD, hC, hMP, hMC, RuntimeIssueSpec]
  | missingObservationSource c unit =>
      have hO := mem_runtimeObservationIssues_iff A now maxAge requireProvenance observations
        (.missingObservationSource c unit)
      have hD := not_mem_runtimeDuplicateIssues_of_tag_ne observations
        (issue := .missingObservationSource c unit) (by simp [RuntimeIssue.tag])
      have hC := not_mem_runtimeConflictIssues_of_tag_ne observations
        (issue := .missingObservationSource c unit) (by simp [RuntimeIssue.tag])
      have hMP := not_mem_runtimeMissingPlacementIssues_of_tag_ne A observations
        (issue := .missingObservationSource c unit) (by simp [RuntimeIssue.tag])
      have hMC := not_mem_runtimeMissingComponentIssues_of_tag_ne A observations
        (issue := .missingObservationSource c unit) (by simp [RuntimeIssue.tag])
      simp [hO, hD, hC, hMP, hMC, RuntimeIssueSpec]
  | missingObservationTimestamp c unit =>
      have hO := mem_runtimeObservationIssues_iff A now maxAge requireProvenance observations
        (.missingObservationTimestamp c unit)
      have hD := not_mem_runtimeDuplicateIssues_of_tag_ne observations
        (issue := .missingObservationTimestamp c unit) (by simp [RuntimeIssue.tag])
      have hC := not_mem_runtimeConflictIssues_of_tag_ne observations
        (issue := .missingObservationTimestamp c unit) (by simp [RuntimeIssue.tag])
      have hMP := not_mem_runtimeMissingPlacementIssues_of_tag_ne A observations
        (issue := .missingObservationTimestamp c unit) (by simp [RuntimeIssue.tag])
      have hMC := not_mem_runtimeMissingComponentIssues_of_tag_ne A observations
        (issue := .missingObservationTimestamp c unit) (by simp [RuntimeIssue.tag])
      simp [hO, hD, hC, hMP, hMC, RuntimeIssueSpec]
  | futureObservation c unit time =>
      have hO := mem_runtimeObservationIssues_iff A now maxAge requireProvenance observations
        (.futureObservation c unit time)
      have hD := not_mem_runtimeDuplicateIssues_of_tag_ne observations
        (issue := .futureObservation c unit time) (by simp [RuntimeIssue.tag])
      have hC := not_mem_runtimeConflictIssues_of_tag_ne observations
        (issue := .futureObservation c unit time) (by simp [RuntimeIssue.tag])
      have hMP := not_mem_runtimeMissingPlacementIssues_of_tag_ne A observations
        (issue := .futureObservation c unit time) (by simp [RuntimeIssue.tag])
      have hMC := not_mem_runtimeMissingComponentIssues_of_tag_ne A observations
        (issue := .futureObservation c unit time) (by simp [RuntimeIssue.tag])
      simp [hO, hD, hC, hMP, hMC, RuntimeIssueSpec]
  | staleObservation c unit age maxA =>
      have hO := mem_runtimeObservationIssues_iff A now maxAge requireProvenance observations
        (.staleObservation c unit age maxA)
      have hD := not_mem_runtimeDuplicateIssues_of_tag_ne observations
        (issue := .staleObservation c unit age maxA) (by simp [RuntimeIssue.tag])
      have hC := not_mem_runtimeConflictIssues_of_tag_ne observations
        (issue := .staleObservation c unit age maxA) (by simp [RuntimeIssue.tag])
      have hMP := not_mem_runtimeMissingPlacementIssues_of_tag_ne A observations
        (issue := .staleObservation c unit age maxA) (by simp [RuntimeIssue.tag])
      have hMC := not_mem_runtimeMissingComponentIssues_of_tag_ne A observations
        (issue := .staleObservation c unit age maxA) (by simp [RuntimeIssue.tag])
      simp [hO, hD, hC, hMP, hMC, RuntimeIssueSpec]
  | duplicateObservation c u =>
      have hO := not_mem_runtimeObservationIssues_of_tag A now maxAge requireProvenance observations
        (issue := .duplicateObservation c u) (by simp [RuntimeIssue.tag])
      have hD := mem_runtimeDuplicateIssues_duplicateObservation observations c u
      have hC := not_mem_runtimeConflictIssues_of_tag_ne observations
        (issue := .duplicateObservation c u) (by simp [RuntimeIssue.tag])
      have hMP := not_mem_runtimeMissingPlacementIssues_of_tag_ne A observations
        (issue := .duplicateObservation c u) (by simp [RuntimeIssue.tag])
      have hMC := not_mem_runtimeMissingComponentIssues_of_tag_ne A observations
        (issue := .duplicateObservation c u) (by simp [RuntimeIssue.tag])
      simp [hO, hD, hC, hMP, hMC, RuntimeIssueSpec]
  | conflictingObservation c u =>
      have hO := not_mem_runtimeObservationIssues_of_tag A now maxAge requireProvenance observations
        (issue := .conflictingObservation c u) (by simp [RuntimeIssue.tag])
      have hC := mem_runtimeConflictIssues_conflictingObservation observations c u
      have hD := not_mem_runtimeDuplicateIssues_of_tag_ne observations
        (issue := .conflictingObservation c u) (by simp [RuntimeIssue.tag])
      have hMP := not_mem_runtimeMissingPlacementIssues_of_tag_ne A observations
        (issue := .conflictingObservation c u) (by simp [RuntimeIssue.tag])
      have hMC := not_mem_runtimeMissingComponentIssues_of_tag_ne A observations
        (issue := .conflictingObservation c u) (by simp [RuntimeIssue.tag])
      simp [hO, hD, hC, hMP, hMC, RuntimeIssueSpec]
  | missingPlacement c u =>
      have hO := not_mem_runtimeObservationIssues_of_tag A now maxAge requireProvenance observations
        (issue := .missingPlacement c u) (by simp [RuntimeIssue.tag])
      have hMP := mem_runtimeMissingPlacementIssues_iff A observations c u
      have hD := not_mem_runtimeDuplicateIssues_of_tag_ne observations
        (issue := .missingPlacement c u) (by simp [RuntimeIssue.tag])
      have hC := not_mem_runtimeConflictIssues_of_tag_ne observations
        (issue := .missingPlacement c u) (by simp [RuntimeIssue.tag])
      have hMC := not_mem_runtimeMissingComponentIssues_of_tag_ne A observations
        (issue := .missingPlacement c u) (by simp [RuntimeIssue.tag])
      simp [hO, hD, hC, hMP, hMC, RuntimeIssueSpec]
  | missingComponent c =>
      have hO := not_mem_runtimeObservationIssues_of_tag A now maxAge requireProvenance observations
        (issue := .missingComponent c) (by simp [RuntimeIssue.tag])
      have hMC := mem_runtimeMissingComponentIssues_iff A observations c
      have hD := not_mem_runtimeDuplicateIssues_of_tag_ne observations
        (issue := .missingComponent c) (by simp [RuntimeIssue.tag])
      have hC := not_mem_runtimeConflictIssues_of_tag_ne observations
        (issue := .missingComponent c) (by simp [RuntimeIssue.tag])
      have hMP := not_mem_runtimeMissingPlacementIssues_of_tag_ne A observations
        (issue := .missingComponent c) (by simp [RuntimeIssue.tag])
      simp [hO, hD, hC, hMP, hMC, RuntimeIssueSpec]

end Architecture

namespace Architecture

theorem mem_runtimeIssues_iff (A : Architecture)
    (observations : List RuntimeObservation) (issue : RuntimeIssue) :
    issue ∈ runtimeIssues A observations ↔
      RuntimeIssueSpec A A.asOf 0 false observations issue := by
  unfold runtimeIssues
  exact mem_runtimeIssuesFor_iff A A.asOf 0 false observations issue

theorem runtimeIssuesFor_eq_nil_iff (A : Architecture)
    (now maxAge : Nat) (requireProvenance : Bool)
    (observations : List RuntimeObservation) :
    runtimeIssuesFor A now maxAge requireProvenance observations = [] ↔
      ∀ issue, ¬ RuntimeIssueSpec A now maxAge requireProvenance observations issue := by
  constructor
  · intro h issue hspec
    have hmem := (mem_runtimeIssuesFor_iff A now maxAge requireProvenance observations issue).2 hspec
    rw [h] at hmem
    simp at hmem
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro issue hmem
    exact h issue ((mem_runtimeIssuesFor_iff A now maxAge requireProvenance observations issue).1 hmem)

theorem runtimeIssues_eq_nil_iff (A : Architecture)
    (observations : List RuntimeObservation) :
    runtimeIssues A observations = [] ↔
      ∀ issue, ¬ RuntimeIssueSpec A A.asOf 0 false observations issue := by
  unfold runtimeIssues
  exact runtimeIssuesFor_eq_nil_iff A A.asOf 0 false observations

end Architecture
