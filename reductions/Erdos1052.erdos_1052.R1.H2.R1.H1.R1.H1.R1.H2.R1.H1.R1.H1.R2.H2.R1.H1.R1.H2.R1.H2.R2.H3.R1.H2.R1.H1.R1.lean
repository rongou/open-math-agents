import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1
import Mathlib

/-! Cover all windows through 127 after the fixed prefix in the case without 43. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators

private def core : Finset ℕ := {5,11,19,23,31,37,47}

private def optional : Finset ℕ := {53,61,71,73,107,127}

private def windows : Finset (Finset ℕ) := ({∅,
      {61},
      {71},
      {73},
      {127},
      {61,127},
      {71,73},
      {71,127},
      {73,127}} : Finset (Finset ℕ))

private def feasible (E : Finset ℕ) : Prop :=
  (∑ r ∈ core ∪ E, (r+1).factorization 3) ≤ 6 ∧
    (∏ r ∈ core ∪ E, (1 + 1/(r:ℚ))) < (9/8 : ℚ)^4

private instance (E : Finset ℕ) : Decidable (feasible E) := by
  unfold feasible
  infer_instance

private theorem feasible_eq : optional.powerset.filter feasible = windows := by
  decide +kernel

private theorem prime_cases :
    (List.range 128).all (fun r ↦ decide
      (r.Prime → 3 < r → r ∉ ({7,17,67,83,331,661} : Finset ℕ) →
       47 < r → r ∈ optional ∨ 7 ∣ r+1 ∨ 17 ∣ r+1 ∨ 13 ∣ r+1 ∨
        (r ≠ 19 ∧ 5 ∣ r+1) ∨ (r ≠ 37 ∧ 19 ∣ r+1))) = true := by
  decide +kernel

private theorem covers :
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    T.filter (· ≤ 47) = core →
    ∃ E ∈ windows, T.filter (· ≤ 127) = core ∪ E := by
  intro p prime high residue far T allowed balance seed
  have low : (2:ℕ)^66 < p := lt_of_le_of_lt (by decide) far
  have data := TernaryStructure.extract prime high residue (by decide : 4 ≤ 4) low allowed balance
  obtain ⟨_, closed, unique⟩ := TernarySupport.Data.support data
  let W := T.filter (· ≤ 127)
  have visible : core ⊆ T.filter (· ≤ 47) := by
    simpa only [seed] using (Finset.Subset.refl core)
  have present : core ⊆ T := visible.trans (filter_subset _ _)
  have coreInWindow : core ⊆ W := by
    intro r member
    obtain ⟨seen, small⟩ := mem_filter.mp (visible member)
    exact mem_filter.mpr ⟨seen, by omega⟩
  have seen5 : 5 ∈ T := present (by decide)
  have seen19 : 19 ∈ T := present (by decide)
  have seen37 : 37 ∈ T := present (by decide)
  have no7 : 7 ∉ T := fun h ↦ (allowed 7 h).2.2 (by decide)
  have no17 : 17 ∉ T := fun h ↦ (allowed 17 h).2.2 (by decide)
  have no13 : 13 ∉ T := fun h ↦
    no7 (closed 13 h 7 (by decide) (by decide) (by decide) (by decide)).1
  have covered : W ⊆ core ∪ optional := by
    intro r member
    obtain ⟨seen, upper⟩ := mem_filter.mp member
    by_cases early : r ≤ 47
    · have h : r ∈ T.filter (· ≤ 47) := mem_filter.mpr ⟨seen, early⟩
      rw [seed] at h
      exact mem_union.mpr (Or.inl h)
    obtain ⟨rp, above, admitted⟩ := allowed r seen
    have bounded : r ∈ List.range 128 := List.mem_range.mpr (by omega)
    rcases of_decide_eq_true (List.all_eq_true.mp prime_cases r bounded) rp above admitted (by omega) with
      inside | d7 | d17 | d13 | ⟨different, d5⟩ | ⟨different, d19⟩
    · exact mem_union.mpr (Or.inr inside)
    · exact (no7 (closed r seen 7 (by decide) (by decide) (by decide) d7).1).elim
    · exact (no17 (closed r seen 17 (by decide) (by decide) (by decide) d17).1).elim
    · exact (no13 (closed r seen 13 (by decide) (by decide) (by decide) d13).1).elim
    · exact (different (unique 5 seen5 r seen 19 seen19 d5 (by decide))).elim
    · exact (different (unique 19 seen19 r seen 37 seen37 d19 (by decide))).elim
  let E := W \ core
  have extras : E ⊆ optional := by
    intro r member
    obtain ⟨small, notCore⟩ := mem_sdiff.mp member
    exact (mem_union.mp (covered small)).resolve_left notCore
  have joined : core ∪ E = W := union_sdiff_of_subset coreInWindow
  have listed : E ∈ optional.powerset.filter feasible := by
    refine mem_filter.mpr ⟨mem_powerset.mpr extras, ?_⟩
    unfold feasible
    rw [joined]
    have subset : W ⊆ T := filter_subset _ _
    exact ⟨TernarySupport.Data.spent_le data subset
      (fun r hr ↦ (mem_filter.mp hr).2.trans (by decide : (127:ℕ) ≤ 2^66)),
      TernarySupport.Data.weight_lt data subset⟩
  rw [feasible_eq] at listed
  exact ⟨E, listed, joined.symm⟩


def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({{5,11,19,23,31,37,47},
      {5,11,19,23,31,37,47,71},
      {5,11,19,23,31,37,47,127},
      {5,11,19,23,31,37,47,71,73},
      {5,11,19,23,31,37,47,71,127}} : Finset (Finset ℕ)), T.filter (· ≤ 127) ≠ W

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({{5,11,19,23,31,37,47,61},
      {5,11,19,23,31,37,47,61,127}} : Finset (Finset ℕ)), T.filter (· ≤ 127) ≠ W

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({{5,11,19,23,31,37,47,73}} : Finset (Finset ℕ)), T.filter (· ≤ 127) ≠ W

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({{5,11,19,23,31,37,47,73,127}} : Finset (Finset ℕ)), T.filter (· ≤ 127) ≠ W

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro g1 g2 g3 g4 p prime high residue far T allowed balance seed
  obtain ⟨E, selected, equation⟩ := covers p prime high residue far T allowed balance seed
  have seen : core ∪ E ∈ windows.image (fun A ↦ core ∪ A) := mem_image.mpr ⟨E, selected, rfl⟩
  have exhaustive : windows.image (fun A ↦ core ∪ A) = ({{5,11,19,23,31,37,47},
      {5,11,19,23,31,37,47,71},
      {5,11,19,23,31,37,47,127},
      {5,11,19,23,31,37,47,71,73},
      {5,11,19,23,31,37,47,71,127}} : Finset (Finset ℕ)) ∪ (({{5,11,19,23,31,37,47,61},
      {5,11,19,23,31,37,47,61,127}} : Finset (Finset ℕ)) ∪ (({{5,11,19,23,31,37,47,73}} : Finset (Finset ℕ)) ∪ (({{5,11,19,23,31,37,47,73,127}} : Finset (Finset ℕ))))) := by
    decide +kernel
  rw [exhaustive] at seen
  have h0 := seen
  rcases mem_union.mp h0 with here | h1
  · exact g1 p prime high residue far T allowed balance (core ∪ E) here equation
  rcases mem_union.mp h1 with here | h2
  · exact g2 p prime high residue far T allowed balance (core ∪ E) here equation
  rcases mem_union.mp h2 with here | h3
  · exact g3 p prime high residue far T allowed balance (core ∪ E) here equation
  exact g4 p prime high residue far T allowed balance (core ∪ E) h3 equation

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1
