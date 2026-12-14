import OMAStatements.S_oeis_a383700
import Mathlib

open OMA.S_oeis_a383700 Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a383700.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, Finset.prod_range_succ, mul_add, coeff_add, coeff_mul_X, coeff_mul_X_zero,
    coeff_mul_C, Nat.reduceSubDiff, Nat.add_sub_cancel]
  push_cast
  ring
