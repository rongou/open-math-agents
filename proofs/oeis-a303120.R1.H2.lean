import OMAReductions.R_oeis_a303120_R1
import Mathlib

/-! The closed form `a(n) = n ^ 2 (-4 + 3 (1 + (-1) ^ n) n ^ 2 + 4 n ^ 4) / 48` holds for every `n`
(sum of `i (N - i)` by induction, then the two parities of `n`); substituting it for the thirteen
terms, the order-12 recurrence is a polynomial identity in `n` and `(-1) ^ n`. -/

namespace OMA.Helpers.A303120H2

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

theorem closed (n : ℕ) :
    (OMA.S_oeis_a303120.a n : ℚ) = (n : ℚ) ^ 2 * (-4 + 3 * (1 + (-1) ^ n) * (n : ℚ) ^ 2 + 4 * (n : ℚ) ^ 4) / 48 := by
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
end OMA.Helpers.A303120H2

open OMA.Helpers.A303120H2 in
theorem OMA.solution : OMA.R_oeis_a303120_R1.H2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
  have e1 : m + 12 - 1 = m + 11 := by omega
  have e2 : m + 12 - 2 = m + 10 := by omega
  have e3 : m + 12 - 3 = m + 9 := by omega
  have e4 : m + 12 - 4 = m + 8 := by omega
  have e5 : m + 12 - 5 = m + 7 := by omega
  have e6 : m + 12 - 6 = m + 6 := by omega
  have e7 : m + 12 - 7 = m + 5 := by omega
  have e8 : m + 12 - 8 = m + 4 := by omega
  have e9 : m + 12 - 9 = m + 3 := by omega
  have e10 : m + 12 - 10 = m + 2 := by omega
  have e11 : m + 12 - 11 = m + 1 := by omega
  have e12 : m + 12 - 12 = m := by omega
  simp only [e1, e2, e3, e4, e5, e7, e8, e9, e10, e11, e12]
  apply @Int.cast_injective ℚ
  push_cast
  simp only [closed]
  push_cast
  ring
