import OMAReductions.R_oeis_a085495_R2

import Mathlib

-- Reduction oeis-a085495.R2.H2.R1 of step oeis-a085495.R2.H2
-- Credit: @tylerdegroff

namespace OMA.R_oeis_a085495_R2_H2_R1

open Matrix

/-- Lagrange's theorem gives the required factor for every strict finite overgroup. -/
def H1 : Prop := ∀ n : ℕ, ∀ A B : Subgroup (GL (Fin n) ℚ),
    Finite B → A < B → 2 * Nat.card A ≤ Nat.card B

/-- Only maximal finite rational groups contained in SL need an order comparison. -/
def H2 : Prop := ∀ n : ℕ, Even n → 12 ≤ n →
    ∀ H : Subgroup (SpecialLinearGroup (Fin n) ℚ), Finite H →
    (∀ B : Subgroup (GL (Fin n) ℚ), Finite B →
      ¬ H.map SpecialLinearGroup.toGL < B) →
    ∃ K : Subgroup (GL (Fin n) ℚ), Finite K ∧ 2 * Nat.card H ≤ Nat.card K

section Proof

theorem overgroup_bound : H1 := by
  intro n A B hB h
  have hlt : Nat.card A < Nat.card B := by
    exact Set.ncard_lt_ncard (show (A : Set (GL (Fin n) ℚ)) ⊂ (B : Set (GL (Fin n) ℚ)) from h)
      (Set.toFinite _)
  obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le h.le
  have hk2 : 2 ≤ k := by
    by_contra! hh
    interval_cases k <;> simp_all
  simpa [hk, Nat.mul_comm] using Nat.mul_le_mul_left (Nat.card A) hk2

theorem main : H1 → H2 → OMA.R_oeis_a085495_R2.H2 := by
  classical
  intro h1 h2 n he hn H hf _
  by_cases h : ∃ B : Subgroup (GL (Fin n) ℚ), Finite B ∧ H.map SpecialLinearGroup.toGL < B
  · obtain ⟨B, hB, hlt⟩ := h
    refine ⟨B, hB, ?_⟩
    have eq := Nat.card_congr (Subgroup.equivMapOfInjective H _ SpecialLinearGroup.toGL_injective).toEquiv
    rw [eq]
    exact h1 n _ B hB hlt
  · exact h2 n he hn H hf (fun B hB hlt => h ⟨B,hB,hlt⟩)

end Proof

end OMA.R_oeis_a085495_R2_H2_R1
