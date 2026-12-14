import OMAReductions.R_oeis_a159715_R1
import Mathlib

open OMA.S_oeis_a159715 PowerSeries

-- oeis-a159715.R1.H1: compare coefficients; for n >= 4 the coefficient is a(n) - 6a(n-1) + 9a(n-2) = 0
-- by the closed form a(n) = 2n 3^(n-2).
theorem OMA.solution : OMA.R_oeis_a159715_R1.H1 := by
  have hL : ((1 : ℚ⟦X⟧) - 3 * X) ^ 2 = 1 - X ^ 1 * C (6 : ℚ) + X ^ 2 * C (9 : ℚ) := by
    rw [show (C (6 : ℚ) : ℚ⟦X⟧) = 6 from map_ofNat _ _, show (C (9 : ℚ) : ℚ⟦X⟧) = 9 from map_ofNat _ _]
    ring
  have hR : (2 : ℚ⟦X⟧) * X ^ 2 * (2 - 3 * X) = X ^ 2 * C (4 : ℚ) - X ^ 3 * C (6 : ℚ) := by
    rw [show (C (4 : ℚ) : ℚ⟦X⟧) = 4 from map_ofNat _ _, show (C (6 : ℚ) : ℚ⟦X⟧) = 6 from map_ofNat _ _]
    ring
  unfold OMA.R_oeis_a159715_R1.H1
  rw [hL, hR]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
    coeff_mk, coeff_X_pow]
  rcases (show n ≤ 3 ∨ 4 ≤ n by omega) with h | h
  · interval_cases n <;> norm_num [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have ac : ∀ j, a (j + 2) = 2 * ((j : ℤ) + 2) * 3 ^ j := by
      intro j; unfold a; rw [if_neg (by omega), show j + 2 - 2 = j by omega]; push_cast; ring
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    rw [show m + 4 - 1 = (m + 1) + 2 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 = (m + 2) + 2 by omega, ac, ac, ac]
    push_cast
    ring
