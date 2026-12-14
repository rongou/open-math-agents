import OMAStatements.S_oeis_a289923
import Mathlib

open PowerSeries OMA.S_oeis_a289923

theorem OMA.solution : type_of% @OMA.S_oeis_a289923.main := by
  set P : PowerSeries ℤ := 1 + X^1 * C 2 + X^2 + X^21 + X^22 * C 2 + X^23 with hP
  have q (k) : weight (k + 21) = weight k + 19 := by unfold weight; omega
  have D : denominator * P = 1 - X^10 - X^11 - X^20 := by
    ext n
    simp only [hP, mul_add, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', mul_one, denominator,
      coeff_mk, coeff_one, coeff_X_pow]
    rcases lt_or_ge n 23 with h | h
    · interval_cases n <;> norm_num [weight]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      simp [pow_succ, q]
      ring
  have E : P = invOfUnit denominator 1 * (1 - X^10 - X^11 - X^20) := by
    rw [← D, ← mul_assoc, mul_comm (invOfUnit _ _), mul_invOfUnit _ _ (by simp [denominator, weight]), one_mul]
  refine fun n => n.strong_induction_on fun n ih => ?_
  have h := congrArg (coeff n) E
  have c : 0 ≤ coeff n P := by
    simp only [hP, map_add, coeff_mul_C, coeff_one, coeff_X_pow]
    positivity
  have H (k) (_ : 0 < k) : 0 ≤ if k ≤ n then coeff (n - k) (invOfUnit denominator 1) else 0 := by
    split_ifs; exacts [ih _ (by omega), le_rfl]
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow'] at h
  unfold a
  linarith [H 10 (by norm_num), H 11 (by norm_num), H 20 (by norm_num)]
