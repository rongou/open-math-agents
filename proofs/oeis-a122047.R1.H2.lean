-- oeis-a122047.R1.H2: coefficients of the product are the order-8 recurrence (proved here via a(n+5) - a(n) = (n+4)(n+5)/2)
-- from n >= 8, and direct values below.
import OMAReductions.R_oeis_a122047_R1
import Mathlib

open OMA.S_oeis_a122047 PowerSeries

namespace OMA.P_a122047

theorem step5 (n : ℕ) : ∃ k : ℤ, a (n + 5) = a n + k ∧ 2 * k = ((n : ℤ) + 4) * ((n : ℤ) + 5) := by
  obtain ⟨k, hk⟩ : Even ((n + 4) * (n + 4 + 1)) := Nat.even_mul_succ_self (n + 4)
  refine ⟨(k : ℤ), ?_, ?_⟩
  · have hk' : ((n : ℤ) + 4) * ((n : ℤ) + 5) = 2 * (k : ℤ) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) hk
      push_cast at this; linarith
    unfold a
    have hF : ((n + 5 : ℕ) : ℤ) ^ 3 + 6 * ((n + 5 : ℕ) : ℤ) ^ 2 + 5 * ((n + 5 : ℕ) : ℤ) =
        ((n : ℤ) ^ 3 + 6 * (n : ℤ) ^ 2 + 5 * (n : ℤ)) + 30 * (k : ℤ) := by
      push_cast; linear_combination 15 * hk'
    rw [hF, Int.add_mul_ediv_left _ _ (by norm_num)]
  · have := congrArg (fun x : ℕ => (x : ℤ)) hk
    push_cast at this; linarith

theorem rec8 (n : ℕ) (hn : 8 ≤ n) : a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) + a (n - 5) - 3 * a (n - 6) +
    3 * a (n - 7) - a (n - 8) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  simp only [show m + 8 - 1 = m + 2 + 5 by omega, show m + 8 - 2 = m + 1 + 5 by omega,
    show m + 8 - 3 = m + 5 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega,
    show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega, show m + 8 = m + 3 + 5 by omega]
  obtain ⟨k3, e3, h3⟩ := step5 (m + 3)
  obtain ⟨k2, e2, h2⟩ := step5 (m + 2)
  obtain ⟨k1, e1, h1⟩ := step5 (m + 1)
  obtain ⟨k0, e0, h0⟩ := step5 m
  rw [show m + 5 = m + 0 + 5 by omega, Nat.add_zero] at e0
  rw [e3, e2, e1, e0]
  push_cast at h3 h2 h1 h0
  have : 2 * (k3 - 3 * k2 + 3 * k1 - k0) = 0 := by linear_combination h3 - 3 * h2 + 3 * h1 - h0
  linarith

end OMA.P_a122047

theorem OMA.solution : OMA.R_oeis_a122047_R1.H2 := by
  have hL : ((1 : ℚ⟦X⟧) + X + X ^ 2 + X ^ 3 + X ^ 4) * (1 - X) ^ 4 =
      1 - X ^ 1 * C (3 : ℚ) + X ^ 2 * C (3 : ℚ) - X ^ 3 * C (1 : ℚ) - X ^ 5 * C (1 : ℚ) +
        X ^ 6 * C (3 : ℚ) - X ^ 7 * C (3 : ℚ) + X ^ 8 * C (1 : ℚ) := by
    simp only [map_ofNat, map_one]; ring
  unfold OMA.R_oeis_a122047_R1.H2
  rw [mul_assoc, hL, show (X : ℚ⟦X⟧) ^ 2 = X ^ 2 * C (1 : ℚ) by simp]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
    coeff_mk, coeff_X_pow]
  rcases (show n ≤ 7 ∨ 8 ≤ n by omega) with h | h
  · interval_cases n <;> simp [a] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    simp only [if_pos (show 1 ≤ m + 8 by omega), if_pos (show 2 ≤ m + 8 by omega),
      if_pos (show 3 ≤ m + 8 by omega), if_pos (show 5 ≤ m + 8 by omega),
      if_pos (show 6 ≤ m + 8 by omega), if_pos (show 7 ≤ m + 8 by omega),
      if_pos (show 8 ≤ m + 8 by omega), if_neg (show m + 8 ≠ 2 by omega)]
    have r := congrArg (fun z : ℤ => (z : ℚ)) (OMA.P_a122047.rec8 (m + 8) (by omega))
    push_cast at r
    rw [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega,
      show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega,
      show m + 8 - 8 = m by omega]
    linarith
