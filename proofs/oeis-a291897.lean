import OMAStatements.S_oeis_a291897
import Mathlib

open OMA.S_oeis_a291897

theorem OMA.solution : type_of% @OMA.S_oeis_a291897.main := by
  intro n hn
  have h : secant (2 * n - 1) = 0 := by rw [secant, if_pos (by omega)]
  have hc : IsCoprime ((2 * (n : ℤ) - 1) ^ 2) (2 ^ (2 * n - 1)) := IsCoprime.pow ⟨-1, n, by ring⟩
  have hm : ((2 * n - 1 : ℕ) : ℤ) = 2 * n - 1 := by omega
  rw [eulerValue, ← hm]
  rw [← hm] at hc
  revert h hc
  generalize 2 * n - 1 = m
  intro h hc
  set q := Rat.divInt (centeredEuler m m) (2 ^ m)
  apply hc.dvd_of_dvd_mul_right
  rw [(Rat.divInt_eq_divInt_iff (by simp) (by positivity)).mp (Rat.num_divInt_den q)]
  apply Dvd.dvd.mul_right
  apply Finset.dvd_sum
  rintro (_|_|j) -
  · simp [h]
  · exact ⟨secant (m - 1), by simp; ring⟩
  · exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _
