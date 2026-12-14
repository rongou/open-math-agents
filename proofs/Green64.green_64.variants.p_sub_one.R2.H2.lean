import OMAReductions.R_Green64_green_64_variants_p_sub_one_R2
import Mathlib

/-! For odd m, 2m + 1 - 1 = 2m has one more prime factor than m. -/

theorem OMA.solution : OMA.R_Green64_green_64_variants_p_sub_one_R2.H2 := by
  intro m hm he
  have hm0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hm)
  rw [show 2 * m + 1 - 1 = 2 * m by omega,
    ArithmeticFunction.cardFactors_mul two_ne_zero hm0,
    ArithmeticFunction.cardFactors_apply_prime Nat.prime_two]
  exact he.one_add
