import OMAStatements.S_oeis_a025756
import Mathlib

-- Shorter proof: @midnitefox.
open OMA.S_oeis_a025756 in
theorem OMA.solution : type_of% @OMA.S_oeis_a025756.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have t (r : ℚ) (j : ℕ) : ((j:ℚ)+1) * Ring.choose r (j+1) = (r - j) * Ring.choose r j := by
    have h := Ring.choose_smul_choose r (Nat.le_succ j)
    simp at h
    linarith
  simp [a, d, term, Finset.sum_range_succ, add_assoc, t (2/3) (k+2), t (2/3) (k+1),
    t (1/3) (k+2), t (1/3) (k+1)]
  grind
