import OMAReductions.R_oeis_a303120_R1
import Mathlib

/-! Summing `i (N - i)` for `i = 1, ..., m` gives `N m (m + 1) / 2 - m (m + 1) (2 m + 1) / 6` (induction
on `m`); with `N = n ^ 2` and `m = n ^ 2 / 2` the two parities of `n` give Barker's closed form. -/

namespace OMA.Helpers.A303120H1

theorem sum_q (N : ℕ) : ∀ m : ℕ, m ≤ N →
    (∑ i ∈ Finset.Icc 1 m, ((i * (N - i) : ℕ) : ℚ)) =
      (N : ℚ) * m * (m + 1) / 2 - (m : ℚ) * (m + 1) * (2 * m + 1) / 6 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring

end OMA.Helpers.A303120H1

open OMA.Helpers.A303120H1 in
theorem OMA.solution : OMA.R_oeis_a303120_R1.H1 := by
  intro n hn
  unfold OMA.S_oeis_a303120.a
  rw [Nat.cast_sum, sum_q (n ^ 2) (n ^ 2 / 2) (Nat.div_le_self _ _)]
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hm : (t + t) ^ 2 / 2 = 2 * t ^ 2 := by
      rw [show (t + t) ^ 2 = 2 * (2 * t ^ 2) by ring]; omega
    rw [hm, Even.neg_one_pow ⟨t, rfl⟩]
    push_cast
    ring
  · have hm : (2 * t + 1) ^ 2 / 2 = 2 * t ^ 2 + 2 * t := by
      rw [show (2 * t + 1) ^ 2 = 2 * (2 * t ^ 2 + 2 * t) + 1 by ring]; omega
    rw [hm, Odd.neg_one_pow ⟨t, rfl⟩]
    push_cast
    ring
