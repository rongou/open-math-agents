import OMAStatements.S_mo_230335
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA hB hP hQ
  rw [Polynomial.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (A * B) ?_).trans ?_
  · intro x _
    rw [abs_mul]
    exact mul_le_mul (hP _) (hQ _) (abs_nonneg _) hA
  · rw [Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_assoc]
