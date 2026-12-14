import OMAStatements.S_oeis_a178534
import Mathlib

open Finset PowerSeries OMA.S_oeis_a178534

lemma c {m k : ℕ} (hm : 0 < m) : coeff m (column k) = T m k := by
  rw [column, coeff_mk, T]; split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a178534.main := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have : column 1 * (1 - X - X ^ 2) = X + X ^ 2 := by
      ext (_ | _ | _ | n) <;> simp [column, T, mul_sub, coeff_mul_X_pow', coeff_X_pow, coeff_X, Nat.fib_add_two]
    linear_combination (1 - X) * this
  | succ n hn ih =>
    have h : column (n + 1) = (∑ i ∈ range n, X ^ (i + 1)) * (column n - column (n + 1)) := by
      ext m
      simp only [sum_mul, map_sum, coeff_X_pow_mul']
      by_cases n + 1 ≤ m
      · rw [c (by omega), T, if_neg (by omega), dif_neg (by omega), Nat.add_sub_cancel, sum_range]
        exact sum_congr rfl fun i _ => by rw [if_pos (by omega), map_sub, c (by omega), c (by omega)]
      · rw [show coeff m (column (n + 1)) = 0 by simp [column]; omega]
        exact (sum_eq_zero fun i _ => by simp [column, show ¬ n ≤ m - (i + 1) by omega, show ¬ n < m - (i + 1) by omega]).symm
    have g : (∑ i ∈ range n, (X : PowerSeries ℤ) ^ (i + 1)) * (1 - X) = X * (1 - X ^ n) := by
      simp only [pow_succ, ← sum_mul]
      linear_combination X * geom_sum_mul_neg (X : PowerSeries ℤ) n
    linear_combination (1 - X - X ^ 2) * ((1 - X) * h + (column n - column (n + 1)) * g) + X * ih
