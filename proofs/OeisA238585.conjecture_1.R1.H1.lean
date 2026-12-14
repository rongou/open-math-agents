import OMAReductions.R_OeisA238585_conjecture_1_R1

-- Credit: @rochefall
-- The previous proof by @ivillar also checks the four divisors of six.

open Finset OeisA238585

theorem OMA.solution : OMA.R_OeisA238585_conjecture_1_R1.H1 := by
  intro n hd
  have hbound := Nat.le_of_dvd (by decide : 0 < 6) hd
  interval_cases n <;> norm_num [a_1, a_2, a_3] at *
  have h13 : Nat.nth Nat.Prime 5 = 13 := by
    rw [← show Nat.count Nat.Prime 13 = 5 by decide]
    exact Nat.nth_count (by norm_num)
  have indices : Ico 1 6 = {1, 2, 3, 4, 5} := by decide
  simp only [a, indices, sum_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, sum_singleton, Nat.reduceSub,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_four_eq_eleven, h13]
  decide +kernel
