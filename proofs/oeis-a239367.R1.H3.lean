-- oeis-a239367.R1.H3: 27 a(n) = 4^n + 36n^2 - 12n - 1 (from 108 b(m) = 36m^2 + 48m + 8 + 27*2^m + 19*(-2)^m),
-- annihilated by (X-1)^3 (4X-1) from n >= 5; small coefficients by computation.
import OMAReductions.R_oeis_a239367_R1
import Mathlib

open OMA.S_oeis_a239367 PowerSeries

namespace OMA.P_a239367

theorem bc (m : ℕ) : 108 * b (m + 1) = 36 * ((m : ℤ) + 1) ^ 2 + 48 * ((m : ℤ) + 1) + 8 +
    27 * 2 ^ (m + 1) + 19 * (-2) ^ (m + 1) := by
  induction m with
  | zero => norm_num [b]
  | succ m ih =>
    have e : b (m + 2) = ((m : ℤ) + 2) ^ 2 + 2 ^ (m + 1) - 2 * b (m + 1) := rfl
    rw [show m + 1 + 1 = m + 2 by ring, e]
    push_cast
    linear_combination (-2 : ℤ) * ih

theorem ac (k : ℕ) : 27 * a (k + 1) = -1 + 4 ^ (k + 1) - 12 * ((k : ℤ) + 1) + 36 * ((k : ℤ) + 1) ^ 2 := by
  have h := bc (2 * k)
  have h1 : (2 : ℤ) ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
  have h2 : (-2 : ℤ) ^ (2 * k + 1) = -2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
  have ha : a (k + 1) = b (2 * k + 1) := by unfold a; congr 1
  rw [h1, h2] at h
  rw [ha]
  push_cast at h
  have : 4 * (27 * b (2 * k + 1)) = 4 * (-1 + 4 ^ (k + 1) - 12 * ((k : ℤ) + 1) + 36 * ((k : ℤ) + 1) ^ 2) := by
    linear_combination h
  linarith

end OMA.P_a239367

theorem OMA.solution : OMA.R_oeis_a239367_R1.H3 := by
  have hL : ((X : ℤ⟦X⟧) - 1) ^ 3 * (4 * X - 1) =
      1 - X ^ 1 * C (7 : ℤ) + X ^ 2 * C (15 : ℤ) - X ^ 3 * C (13 : ℤ) + X ^ 4 * C (4 : ℤ) := by
    simp only [map_ofNat]; ring
  have hR : (-X * (7 * X ^ 2 + 2 * X - 1) : ℤ⟦X⟧) =
      X ^ 1 * C (1 : ℤ) - X ^ 2 * C (2 : ℤ) - X ^ 3 * C (7 : ℤ) := by
    simp only [map_ofNat, map_one]; ring
  unfold OMA.R_oeis_a239367_R1.H3
  rw [hL, hR]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
    coeff_mk, coeff_X_pow]
  rcases (show n ≤ 4 ∨ 5 ≤ n by omega) with h | h
  · interval_cases n <;> simp [a, b] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [if_pos (show 1 ≤ m + 5 by omega), if_pos (show 2 ≤ m + 5 by omega),
      if_pos (show 3 ≤ m + 5 by omega), if_pos (show 4 ≤ m + 5 by omega),
      if_neg (show m + 5 ≠ 1 by omega), if_neg (show m + 5 ≠ 2 by omega),
      if_neg (show m + 5 ≠ 3 by omega),
      if_neg (show m + 5 ≠ 0 by omega), if_neg (show m + 5 - 1 ≠ 0 by omega),
      if_neg (show m + 5 - 2 ≠ 0 by omega), if_neg (show m + 5 - 3 ≠ 0 by omega),
      if_neg (show m + 5 - 4 ≠ 0 by omega)]
    rw [show m + 5 - 1 = (m + 3) + 1 by omega, show m + 5 - 2 = (m + 2) + 1 by omega,
      show m + 5 - 3 = (m + 1) + 1 by omega, show m + 5 - 4 = m + 1 by omega,
      show m + 5 = (m + 4) + 1 by omega]
    have e4 := OMA.P_a239367.ac (m + 4)
    have e3 := OMA.P_a239367.ac (m + 3)
    have e2 := OMA.P_a239367.ac (m + 2)
    have e1 := OMA.P_a239367.ac (m + 1)
    have e0 := OMA.P_a239367.ac m
    push_cast at e4 e3 e2 e1 e0
    have : 27 * (a (m + 4 + 1) - a (m + 3 + 1) * 7 + a (m + 2 + 1) * 15 - a (m + 1 + 1) * 13 +
        a (m + 1) * 4) = 0 := by
      linear_combination e4 - 7 * e3 + 15 * e2 - 13 * e1 + 4 * e0
    linarith
