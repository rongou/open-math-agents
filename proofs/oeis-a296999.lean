import OMAStatements.S_oeis_a296999
import Mathlib

namespace OMA.S_oeis_a296999
open PowerSeries

set_option maxHeartbeats 0 in
lemma Eall (m : ℕ) : (1 : ℚ) * a (m + 24) + (-3 : ℚ) * a (m + 23) + (1 : ℚ) * a (m + 22) + (4 : ℚ) * a (m + 21) + (-4 : ℚ) * a (m + 20) + (4 : ℚ) * a (m + 19) + (-5 : ℚ) * a (m + 18) + (-1 : ℚ) * a (m + 17) + (5 : ℚ) * a (m + 16) + (-6 : ℚ) * a (m + 15) + (10 : ℚ) * a (m + 14) + (-8 : ℚ) * a (m + 13) + (0 : ℚ) * a (m + 12) + (8 : ℚ) * a (m + 11) + (-10 : ℚ) * a (m + 10) + (6 : ℚ) * a (m + 9) + (-5 : ℚ) * a (m + 8) + (1 : ℚ) * a (m + 7) + (5 : ℚ) * a (m + 6) + (-4 : ℚ) * a (m + 5) + (4 : ℚ) * a (m + 4) + (-4 : ℚ) * a (m + 3) + (-1 : ℚ) * a (m + 2) + (3 : ℚ) * a (m + 1) + (-1 : ℚ) * a (m + 0) = 0 := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 12 ∧ m = 12 * k + r := ⟨m / 12, m % 12, by omega, by omega⟩
  have h : ∀ c, (12*k+c)%2 = c%2 ∧ (12*k+c)%4 = c%4 ∧ (12*k+c)%6 = c%6 := fun c => ⟨by omega, by omega, by omega⟩
  interval_cases r <;> simp only [a, add_assoc, h] <;> norm_num <;> ring

end OMA.S_oeis_a296999

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a296999.main := by
  open OMA.S_oeis_a296999 PowerSeries in
  refine ⟨?_, ?_⟩
  · have hP : ((1 - X) ^ 9 * (1 + X) ^ 5 * (1 - X + X ^ 2) * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) ^ 2 : PowerSeries ℚ) = X ^ 0 * C (1:ℚ) - X ^ 1 * C (3:ℚ) + X ^ 2 * C (1:ℚ) + X ^ 3 * C (4:ℚ) - X ^ 4 * C (4:ℚ) + X ^ 5 * C (4:ℚ) - X ^ 6 * C (5:ℚ) - X ^ 7 * C (1:ℚ) + X ^ 8 * C (5:ℚ) - X ^ 9 * C (6:ℚ) + X ^ 10 * C (10:ℚ) - X ^ 11 * C (8:ℚ) + X ^ 13 * C (8:ℚ) - X ^ 14 * C (10:ℚ) + X ^ 15 * C (6:ℚ) - X ^ 16 * C (5:ℚ) + X ^ 17 * C (1:ℚ) + X ^ 18 * C (5:ℚ) - X ^ 19 * C (4:ℚ) + X ^ 20 * C (4:ℚ) - X ^ 21 * C (4:ℚ) - X ^ 22 * C (1:ℚ) + X ^ 23 * C (3:ℚ) - X ^ 24 * C (1:ℚ) := by
      simp only [map_ofNat, map_one, pow_zero, pow_one, mul_one]
      ring
    have hR : (X ^ 2 * (1 + 14 * X + 176 * X ^ 2 + 893 * X ^ 3 + 2861 * X ^ 4 + 6847 * X ^ 5 + 12704 * X ^ 6 + 20412 * X ^ 7 + 27052 * X ^ 8 + 33142 * X ^ 9 + 33910 * X ^ 10 + 33289 * X ^ 11 + 26586 * X ^ 12 + 20709 * X ^ 13 + 12212 * X ^ 14 + 7178 * X ^ 15 + 2639 * X ^ 16 + 1094 * X ^ 17 + 134 * X ^ 18 + 68 * X ^ 19 - 3 * X ^ 20 + 2 * X ^ 21) : PowerSeries ℚ) = C (1:ℚ) * X ^ 2 + C (14:ℚ) * X ^ 3 + C (176:ℚ) * X ^ 4 + C (893:ℚ) * X ^ 5 + C (2861:ℚ) * X ^ 6 + C (6847:ℚ) * X ^ 7 + C (12704:ℚ) * X ^ 8 + C (20412:ℚ) * X ^ 9 + C (27052:ℚ) * X ^ 10 + C (33142:ℚ) * X ^ 11 + C (33910:ℚ) * X ^ 12 + C (33289:ℚ) * X ^ 13 + C (26586:ℚ) * X ^ 14 + C (20709:ℚ) * X ^ 15 + C (12212:ℚ) * X ^ 16 + C (7178:ℚ) * X ^ 17 + C (2639:ℚ) * X ^ 18 + C (1094:ℚ) * X ^ 19 + C (134:ℚ) * X ^ 20 + C (68:ℚ) * X ^ 21 - C (3:ℚ) * X ^ 22 + C (2:ℚ) * X ^ 23 := by
      simp only [map_ofNat, map_one, pow_zero, pow_one, mul_one]
      ring
    rw [hP, hR]
    ext n
    conv_rhs => simp only [map_add, map_sub, coeff_C_mul_X_pow]
    simp only [mul_add, mul_sub, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', map_add, map_sub, coeff_mk]
    by_cases hn : 24 ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 24 := ⟨n - 24, by omega⟩
      have h := Eall m
      simp only [Nat.reduceSubDiff, Nat.reduceEqDiff, le_add_iff_nonneg_left, zero_le, if_true, if_false, add_zero, sub_zero]
      simp only [add_zero] at h
      linarith [h]
    · interval_cases n <;> norm_num [a]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 24 := ⟨n - 24, by omega⟩
    have h := Eall m
    simp only [Nat.reduceSubDiff, add_zero] at h ⊢
    linarith
