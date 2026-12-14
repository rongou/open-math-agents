-- oeis-a223907.R1: |s(4,m)| = 0,6,11,6,1 gives a(n) = 6*2^n + 11*3^n + 6*4^n + 5^n; the g.f. denominator has roots 1/2..1/5.
import OMAReductions.R_oeis_a223907_R1
import Mathlib

open OMA.S_oeis_a223907 PowerSeries

namespace OMA.P_a223907

theorem ac (n : ℕ) : a n = 6 * 2 ^ n + 11 * 3 ^ n + 6 * 4 ^ n + 5 ^ n := by
  unfold a hatc
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have s0 : Nat.stirlingFirst 4 0 = 0 := by decide
  have s1 : Nat.stirlingFirst 4 1 = 6 := by decide
  have s2 : Nat.stirlingFirst 4 2 = 11 := by decide
  have s3 : Nat.stirlingFirst 4 3 = 6 := by decide
  have s4 : Nat.stirlingFirst 4 4 = 1 := by decide
  rw [s0, s1, s2, s3, s4]
  push_cast
  ring

end OMA.P_a223907

theorem OMA.solution : OMA.R_oeis_a223907_R1.H2 := by
  have hL : ((2 : ℤ⟦X⟧) * X - 1) * (3 * X - 1) * (4 * X - 1) * (5 * X - 1) =
      1 - X ^ 1 * C (14 : ℤ) + X ^ 2 * C (71 : ℤ) - X ^ 3 * C (154 : ℤ) + X ^ 4 * C (120 : ℤ) := by
    simp only [map_ofNat]; ring
  have hR : (-2 : ℤ⟦X⟧) * X * (1440 * X ^ 3 - 1346 * X ^ 2 + 396 * X - 37) =
      X ^ 1 * C (74 : ℤ) - X ^ 2 * C (792 : ℤ) + X ^ 3 * C (2692 : ℤ) - X ^ 4 * C (2880 : ℤ) := by
    simp only [map_ofNat]; ring
  unfold OMA.R_oeis_a223907_R1.H2 A
  rw [hL, hR]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
    coeff_mk, coeff_X_pow]
  rcases (show n ≤ 4 ∨ 5 ≤ n by omega) with h | h
  · interval_cases n <;> norm_num [OMA.P_a223907.ac]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [if_pos (show 1 ≤ m + 5 by omega), if_pos (show 2 ≤ m + 5 by omega),
      if_pos (show 3 ≤ m + 5 by omega), if_pos (show 4 ≤ m + 5 by omega),
      if_neg (show m + 5 ≠ 1 by omega), if_neg (show m + 5 ≠ 2 by omega),
      if_neg (show m + 5 ≠ 3 by omega), if_neg (show m + 5 ≠ 4 by omega),
      if_neg (show m + 5 ≠ 0 by omega), if_neg (show m + 5 - 1 ≠ 0 by omega),
      if_neg (show m + 5 - 2 ≠ 0 by omega), if_neg (show m + 5 - 3 ≠ 0 by omega),
      if_neg (show m + 5 - 4 ≠ 0 by omega)]
    rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
    simp only [OMA.P_a223907.ac, pow_succ]
    ring
