-- oeis-a167440.R1.H3: the denominator has constant coefficient -1, so it suffices to show mk a * D = N;
-- coefficients from a(n) = 2^n (5 - 5*4^n + 16^n).
import OMAReductions.R_oeis_a167440_R1
import Mathlib

open OMA.S_oeis_a167440

namespace OMA.P_a167440

open Polynomial in
theorem t5 (x : ℚ) : (Chebyshev.T ℚ 5).eval x = 16 * x ^ 5 - 20 * x ^ 3 + 5 * x := by
  have h2 := Chebyshev.T_add_two ℚ 0
  have h3 := Chebyshev.T_add_two ℚ 1
  have h4 := Chebyshev.T_add_two ℚ 2
  have h5 := Chebyshev.T_add_two ℚ 3
  norm_num at h2 h3 h4 h5
  rw [h5, h4, h3, h2]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_one]
  ring

theorem closed (k : ℕ) : a (k + 1) = 2 ^ (k + 1) * (5 - 5 * 4 ^ (k + 1) + 16 ^ (k + 1)) := by
  unfold a gegenbauerC
  rw [show k + 1 - 1 = k by omega]
  push_cast
  rw [t5]
  have e4 : (4 : ℚ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e16 : (16 : ℚ) ^ k = (2 ^ k) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [pow_succ (4 : ℚ), pow_succ (16 : ℚ), e4, e16]
  ring

end OMA.P_a167440

open PowerSeries in
theorem OMA.solution : OMA.R_oeis_a167440_R1.H3 := by
  unfold OMA.R_oeis_a167440_R1.H3 G
  have hc : constantCoeff ((2 * X - 1) * (8 * X - 1) * (32 * X - 1) : ℚ⟦X⟧) ≠ 0 := by
    simp [map_sub, map_mul]
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hc]
  have hL : ((2 : ℚ⟦X⟧) * X - 1) * (8 * X - 1) * (32 * X - 1) =
      X ^ 0 * C (-1 : ℚ) + X ^ 1 * C (42 : ℚ) - X ^ 2 * C (336 : ℚ) + X ^ 3 * C (512 : ℚ) := by
    simp only [map_ofNat, map_neg, map_one]; ring
  have hR : (-2 : ℚ⟦X⟧) * X * (256 * X ^ 2 + 320 * X + 1) =
      X ^ 1 * C (-2 : ℚ) - X ^ 2 * C (640 : ℚ) - X ^ 3 * C (512 : ℚ) := by
    simp only [map_ofNat, map_neg]; ring
  rw [hL, hR]
  ext n
  simp only [mul_add, mul_sub, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
    coeff_mk, coeff_X_pow]
  rcases (show n ≤ 3 ∨ 4 ≤ n by omega) with h | h
  · interval_cases n <;> simp [OMA.P_a167440.closed] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [if_pos (show 1 ≤ m + 4 by omega), if_pos (show 2 ≤ m + 4 by omega),
      if_pos (show 3 ≤ m + 4 by omega), if_pos (show 0 ≤ m + 4 by omega),
      if_neg (show m + 4 ≠ 1 by omega), if_neg (show m + 4 ≠ 2 by omega),
      if_neg (show m + 4 ≠ 3 by omega),
      if_neg (show m + 4 - 0 ≠ 0 by omega), if_neg (show m + 4 - 1 ≠ 0 by omega),
      if_neg (show m + 4 - 2 ≠ 0 by omega), if_neg (show m + 4 - 3 ≠ 0 by omega)]
    rw [show m + 4 - 0 = (m + 3) + 1 by omega, show m + 4 - 1 = (m + 2) + 1 by omega,
      show m + 4 - 2 = (m + 1) + 1 by omega, show m + 4 - 3 = m + 1 by omega]
    simp only [OMA.P_a167440.closed]
    ring
