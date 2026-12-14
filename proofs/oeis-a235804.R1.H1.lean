-- oeis-a235804.R1: A(n,k) = n - 2 + k 2^(n-3) is linear in k and of the form p(m) + k 2^m in m = n - 3; compare coefficients.
import OMAReductions.R_oeis_a235804_R1
import Mathlib

open OMA.S_oeis_a235804 PowerSeries

theorem OMA.solution : OMA.R_oeis_a235804_R1.H1 := by
  intro n hn
  have hL : ((1 : ℤ⟦X⟧) - X) ^ 2 = 1 - X ^ 1 * C (2 : ℤ) + X ^ 2 * C (1 : ℤ) := by
    simp only [map_ofNat, map_one]; ring
  rw [hL, show C ((n : ℤ) - 2) + C (2 ^ (n - 3) - ((n : ℤ) - 2)) * X =
    X ^ 0 * C ((n : ℤ) - 2) + X ^ 1 * C (2 ^ (n - 3) - ((n : ℤ) - 2)) by ring]
  ext k
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
    coeff_mk, coeff_X_pow]
  rcases (show k ≤ 1 ∨ 2 ≤ k by omega) with h | h
  · interval_cases k <;> simp [A] <;> ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp only [if_pos (show 1 ≤ m + 2 by omega), if_pos (show 2 ≤ m + 2 by omega),
      if_neg (show m + 2 ≠ 0 by omega), if_neg (show m + 2 ≠ 1 by omega),
      show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, A]
    push_cast
    ring
