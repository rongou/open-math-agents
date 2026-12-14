import OMAStatements.S_oeis_a265716
import Mathlib

open Nat

open OMA.S_oeis_a265716 in
theorem OMA.solution : type_of% @OMA.S_oeis_a265716.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a, impl, A003817]
  unfold a impl A003817
  rw [if_neg hn.ne', show size (2 * n) = size n + 1 by
    rw [show 2 * n = n <<< 1 by rw [shiftLeft_eq]; ring]; exact size_shiftLeft hn.ne' 1]
  have hL : 0 < size n := size_pos.mpr hn
  have hnL : n < 2 ^ size n := lt_size_self n
  have hLn : 2 ^ (size n - 1) ≤ n := lt_size.mp (by omega)
  generalize size n = L at hL hnL hLn
  have hpow : 2 ^ L = 2 * 2 ^ (L - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hp : 2 ^ (L + 1) = 2 ^ L * 2 := pow_succ 2 L
  have h2n : (2 * n).testBit L = true := by
    rw [show 2 * n = 2 ^ L + (2 * n - 2 ^ L) by omega, testBit_two_pow_add_eq,
      testBit_lt_two_pow (by omega)]; rfl
  rw [show 2 ^ (L + 1) - 1 - n = 2 ^ L + (2 ^ L - 1 - n) by omega]
  apply eq_of_testBit_eq
  intro i
  rw [testBit_lor, testBit_lor]
  rcases lt_trichotomy i L with h | rfl | h
  · rw [testBit_two_pow_add_gt h]
  · simp [h2n]
  · have := Nat.pow_le_pow_right two_pos h
    rw [testBit_lt_two_pow (by omega), testBit_lt_two_pow (by omega), testBit_lt_two_pow (by omega)]
