import OMAReductions.R_oeis_a114698_R1
import Mathlib

open OMA.S_oeis_a114698 PowerSeries

-- oeis-a114698.R1.H1: compare coefficients; from n >= 3 the coefficient is a second difference of the
-- linear branch 20n - 22, hence 0.
theorem OMA.solution : OMA.R_oeis_a114698_R1.H1 := by
  have hL : ((1 : ℚ⟦X⟧) - X) ^ 2 = 1 - X ^ 1 * C (2 : ℚ) + X ^ 2 * C (1 : ℚ) := by
    rw [show (C (2 : ℚ) : ℚ⟦X⟧) = 2 from map_ofNat _ _, map_one]
    ring
  have hR : (1 : ℚ⟦X⟧) + 16 * X + 3 * X ^ 2 = X ^ 0 * C (1 : ℚ) + X ^ 1 * C (16 : ℚ) + X ^ 2 * C (3 : ℚ) := by
    rw [show (C (16 : ℚ) : ℚ⟦X⟧) = 16 from map_ofNat _ _, show (C (3 : ℚ) : ℚ⟦X⟧) = 3 from map_ofNat _ _,
      map_one]
    ring
  unfold OMA.R_oeis_a114698_R1.H1
  rw [hL, hR]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
    coeff_mk, coeff_X_pow]
  rcases (show n ≤ 2 ∨ 3 ≤ n by omega) with h | h
  · interval_cases n <;> norm_num [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have ac : ∀ j, a (j + 2) = 20 * ((j : ℤ) + 2) - 22 := by
      intro j; unfold a; rw [if_neg (by omega)]; push_cast; ring
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [show m + 3 - 1 + 1 = (m + 1) + 2 by omega, show m + 3 - 2 + 1 = m + 2 by omega,
      show m + 3 + 1 = (m + 2) + 2 by omega, ac, ac, ac]
    push_cast
    ring
