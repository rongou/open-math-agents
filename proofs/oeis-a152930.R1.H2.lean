-- oeis-a152930.R1.H2: a(0) = 0, a(1) = R + S = 7, a(2) = R lambda + S delta = 176 (lambda + delta = 25), and the
-- recurrence a(n) = 25 a(n-1) - a(n-2) for n >= 3 kills the higher coefficients.
import OMAReductions.R_oeis_a152930_R1
import Mathlib

open OMA.S_oeis_a152930 PowerSeries

namespace OMA.P_a152930

theorem vals : aa 2 2 = 8 ∧ bb 2 2 = 15 ∧ cc 2 2 = 9 ∧ dd 2 2 = 17 := by
  have f0 : fibR 0 = 0 := by simp [fibR]
  have f1 : fibR 1 = 1 := by simp [fibR]
  have f2 : fibR 2 = 1 := by simp [fibR]
  have f3 : fibR 3 = 2 := by simp [fibR, Nat.fib_add_two]
  have f4 : fibR 4 = 3 := by simp [fibR, Nat.fib_add_two]
  have f5 : fibR 5 = 5 := by simp [fibR, Nat.fib_add_two]
  have f6 : fibR 6 = 8 := by simp [fibR, Nat.fib_add_two]
  have l4 : lucR 4 = 7 := by simp only [lucR]; norm_num [f3, f5]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [aa]; norm_num [l4, f0, f1, f6]
  · simp only [bb]; norm_num [l4, f1, f2, f6]
  · simp only [cc]; norm_num [f0, f1, f4, f6]
  · simp only [dd]; norm_num [f1, f2, f4, f6]

theorem roots : lamb 2 2 ^ 2 = 25 * lamb 2 2 - 1 ∧ delt 2 2 ^ 2 = 25 * delt 2 2 - 1 := by
  obtain ⟨ha, hb, hc, hd⟩ := vals
  have hs : Real.sqrt 621 ^ 2 = 621 := Real.sq_sqrt (by norm_num)
  constructor
  · simp only [lamb, ha, hb, hc, hd]
    rw [show ((17 : ℝ) - 8) ^ 2 + 4 * 15 * 9 = 621 by norm_num]
    linear_combination (1 / 4 : ℝ) * hs
  · simp only [delt, ha, hb, hc, hd]
    rw [show ((17 : ℝ) - 8) ^ 2 + 4 * 15 * 9 = 621 by norm_num]
    linear_combination (1 / 4 : ℝ) * hs

theorem rec2 (n : ℕ) (hn : 3 ≤ n) : a n = 25 * a (n - 1) - a (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨hl, hd⟩ := roots
  simp only [a, show k + 3 - 2 = k + 1 by omega,
    if_neg (show k + 3 ≠ 0 by omega), if_neg (show k + 2 ≠ 0 by omega), if_neg (show k + 1 ≠ 0 by omega),
    show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
  linear_combination (RR 2 2 * lamb 2 2 ^ k) * hl + (SS 2 2 * delt 2 2 ^ k) * hd

theorem vals2 : lucR 4 = 7 ∧ fibR 6 = 8 := by
  have f3 : fibR 3 = 2 := by simp [fibR, Nat.fib_add_two]
  have f5 : fibR 5 = 5 := by simp [fibR, Nat.fib_add_two]
  refine ⟨?_, by simp [fibR, Nat.fib_add_two]⟩
  simp only [lucR]; norm_num [f3, f5]

theorem init : a 0 = 0 ∧ a 1 = 7 ∧ a 2 = 176 := by
  obtain ⟨ha, hb, hc, hd⟩ := vals
  obtain ⟨l4, f6⟩ := vals2
  have hs : Real.sqrt 621 ^ 2 = 621 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 621 ≠ 0 := by positivity
  have hlam : lamb 2 2 = (25 + Real.sqrt 621) / 2 := by
    simp only [lamb, ha, hb, hc, hd]
    rw [show ((17 : ℝ) - 8) ^ 2 + 4 * 15 * 9 = 621 by norm_num]; ring
  have hdel : delt 2 2 = (25 - Real.sqrt 621) / 2 := by
    simp only [delt, ha, hb, hc, hd]
    rw [show ((17 : ℝ) - 8) ^ 2 + 4 * 15 * 9 = 621 by norm_num]; ring
  have hR : RR 2 2 = (7 * ((25 + Real.sqrt 621) / 2) + 1) / Real.sqrt 621 := by
    simp only [RR, l4, f6, hb, hd, ha, hlam]
    congr 1 <;> ring
  have hS : SS 2 2 = (7 * ((25 + Real.sqrt 621) / 2) - 176) / Real.sqrt 621 := by
    simp only [SS, l4, f6, hb, hd, ha, hlam]
    congr 1 <;> ring
  refine ⟨by simp [a], ?_, ?_⟩
  · simp only [a, if_neg (show (1 : ℕ) ≠ 0 by norm_num), show 1 - 1 = 0 from rfl, pow_zero, mul_one, hR, hS]
    field_simp
    ring
  · simp only [a, if_neg (show (2 : ℕ) ≠ 0 by norm_num), show 2 - 1 = 1 from rfl, pow_one, hR, hS, hlam, hdel]
    field_simp
    ring

end OMA.P_a152930

theorem OMA.solution : OMA.R_oeis_a152930_R1.H2 := by
  have hL : (1 : ℝ⟦X⟧) - 25 * X + X ^ 2 = 1 - X ^ 1 * C (25 : ℝ) + X ^ 2 * C (1 : ℝ) := by
    simp only [map_ofNat, map_one]; ring
  have hR : (X : ℝ⟦X⟧) * (7 + X) = X ^ 1 * C (7 : ℝ) + X ^ 2 * C (1 : ℝ) := by
    simp only [map_ofNat, map_one]; ring
  obtain ⟨i0, i1, i2⟩ := OMA.P_a152930.init
  unfold OMA.R_oeis_a152930_R1.H2
  rw [hL, hR]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
    coeff_mk, coeff_X_pow]
  rcases (show n ≤ 2 ∨ 3 ≤ n by omega) with h | h
  · interval_cases n <;> simp [i0, i1, i2] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    simp only [if_pos (show 1 ≤ m + 3 by omega), if_pos (show 2 ≤ m + 3 by omega),
      if_neg (show m + 3 ≠ 1 by omega), if_neg (show m + 3 ≠ 2 by omega)]
    rw [OMA.P_a152930.rec2 (m + 3) (by omega)]
    ring
