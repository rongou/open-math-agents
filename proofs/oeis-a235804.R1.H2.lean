-- oeis-a235804.R1: A(n,k) = n - 2 + k 2^(n-3) is linear in k and of the form p(m) + k 2^m in m = n - 3; compare coefficients.
import OMAReductions.R_oeis_a235804_R1
import Mathlib

open OMA.S_oeis_a235804 PowerSeries

theorem OMA.solution : OMA.R_oeis_a235804_R1.H2 := by
  intro k
  have hL : ((1 : ℤ⟦X⟧) - 2 * X) * (1 - X) ^ 2 =
      1 - X ^ 1 * C (4 : ℤ) + X ^ 2 * C (5 : ℤ) - X ^ 3 * C (2 : ℤ) := by
    simp only [map_ofNat]; ring
  rw [hL, show C ((k : ℤ) + 1) - C (2 * ((k : ℤ) + 1)) * X + C (k : ℤ) * X ^ 2 =
    X ^ 0 * C ((k : ℤ) + 1) - X ^ 1 * C (2 * ((k : ℤ) + 1)) + X ^ 2 * C (k : ℤ) by ring]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
    coeff_mk, coeff_X_pow]
  have hA : ∀ m, A (m + 3) k = (m : ℤ) + 1 + (k : ℤ) * 2 ^ m := by
    intro m; simp only [A, show m + 3 - 3 = m by omega]; push_cast; ring
  rcases (show n ≤ 2 ∨ 3 ≤ n by omega) with h | h
  · interval_cases n <;> simp [hA] <;> ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    simp only [if_pos (show 1 ≤ m + 3 by omega), if_pos (show 2 ≤ m + 3 by omega),
      if_pos (show 3 ≤ m + 3 by omega),
      if_neg (show m + 3 ≠ 0 by omega), if_neg (show m + 3 ≠ 1 by omega), if_neg (show m + 3 ≠ 2 by omega),
      show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, hA]
    push_cast
    ring
