import OMAReductions.R_mse_4815847_R2_H1_R2

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- Statement by @mgv27. The prime-power reduction and column formula are by @Oceanswave.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0df18805cd256be8e0ad5156fa6604eafaf8507f/reductions/mse-4815847.R2.H1.R2.lean
-- This proof needs no congruence and works for any integer boundary q.

namespace PascalCut

open Finset

/-- After reflecting the second sum, the two ranges partition positions
2 through N−1 of the last row. -/
lemma two_ranges {N q : ℕ} (hq : 0 < q) (hl : q < N) :
    (∑ k ∈ Ioo 0 q, N.choose (k+1)) + (∑ k ∈ Ioo 0 (N-q), N.choose k)
      + N + 2 = 2^N := by
  have shift : (∑ k ∈ Ioo 0 q, N.choose (k+1)) = ∑ i ∈ Ico 2 (q+1), N.choose i := by
    refine sum_nbij' (fun k => k+1) (fun i => i-1) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi; simp only [mem_Ioo, mem_Ico] at * <;> first | rfl | omega
  have flip : (∑ k ∈ Ioo 0 (N-q), N.choose k) = ∑ i ∈ Ico (q+1) N, N.choose i := by
    refine sum_nbij' (fun k => N-k) (fun i => N-i) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [mem_Ioo, mem_Ico] at *; omega
    · intro i hi; simp only [mem_Ioo, mem_Ico] at *; omega
    · intro i hi; rw [mem_Ioo] at hi; omega
    · intro i hi; rw [mem_Ico] at hi; omega
    · intro i hi; rw [mem_Ioo] at hi; exact (Nat.choose_symm (by omega)).symm
  rw [shift, flip, sum_Ico_consecutive _ (by omega) (by omega)]
  have total := Nat.sum_range_choose N
  rw [sum_range_succ, Nat.choose_self, ← sum_range_add_sum_Ico _ (show 2 ≤ N by omega)] at total
  simp only [sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right] at total
  omega

/-- No column from q onward contributes. Earlier columns contain at most
their entries through row N−1, with the bottom cell also allowed below N−q. -/
theorem deficit {N q : ℕ} (hq : 0 < q) (hl : q < N) (height : ℕ → ℕ)
    (edge : ∀ k, q ≤ k → height k ≤ k)
    (bottom : ∀ k, N-q ≤ k → height k < N) :
    (∑ k ∈ Ioo 0 N, ((min N (height k) + 1).choose (k+1) - 1)) + N+1+q ≤ 2^N := by
  have col (k : ℕ) (hk : k ∈ Ioo 0 N) :
      ((min N (height k) + 1).choose (k+1) - 1) + (if k < q then 1 else 0) ≤
      (if k < q then N.choose (k+1) else 0) + (if k < N-q then N.choose k else 0) := by
    rw [mem_Ioo] at hk
    by_cases h : k < q
    · rw [if_pos h, if_pos h]
      have hp := Nat.choose_pos (show k+1 ≤ N by omega)
      by_cases last : k < N-q
      · rw [if_pos last]
        have hle := Nat.choose_le_choose (k+1) (show min N (height k)+1 ≤ N+1 by omega)
        rw [Nat.choose_succ_succ N k] at hle
        simp only [Nat.succ_eq_add_one] at hle
        omega
      · rw [if_neg last]
        have := bottom k (by omega)
        have hle := Nat.choose_le_choose (k+1) (show min N (height k)+1 ≤ N by omega)
        omega
    · rw [if_neg h, if_neg h]
      have := edge k (by omega)
      have hle := Nat.choose_le_choose (k+1) (show min N (height k)+1 ≤ k+1 by omega)
      rw [Nat.choose_self] at hle
      omega
  have sub (j : ℕ) (hj : j ≤ N) : (Ioo 0 N).filter (fun k => k < j) = Ioo 0 j := by
    ext k
    simp only [mem_filter, mem_Ioo]
    omega
  have s := sum_le_sum col
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter,
    sub q hl.le, sub (N-q) (Nat.sub_le ..), sum_const, Nat.card_Ioo,
    smul_eq_mul, mul_one] at s
  have := two_ranges hq hl
  omega

theorem corner {N q : ℕ} (hq : 0 < q) (hl : q < N) {u d : ℚ} (hu : 0 < u)
    (edge : d < ((q+1 : ℕ) : ℚ) + u*q) (bottom : d < (N : ℚ) + u*(N-q : ℕ)) :
    (∑ k ∈ Ioo 0 N, ((min N ⌊d-u*k⌋₊+1).choose (k+1)-1)) + N+1+q ≤ 2^N := by
  apply deficit hq hl (fun k => ⌊d-u*k⌋₊)
  · intro k hk
    have le : ⌊d-u*k⌋₊ < q+1 := by
      rw [Nat.floor_lt' (by omega)]
      linarith [mul_le_mul_of_nonneg_left (show (q : ℚ) ≤ k by exact_mod_cast hk) hu.le]
    omega
  · intro k hk
    rw [Nat.floor_lt' (by omega)]
    linarith [mul_le_mul_of_nonneg_left (show ((N-q : ℕ) : ℚ) ≤ k by exact_mod_cast hk) hu.le]

end PascalCut

theorem OMA.solution : OMA.R_mse_4815847_R2_H1_R2.H2 := by
  intro N p e hp u d _ _ hq hu lower _ _ edge bottom _
  have lt : p^e < N := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, mul_zero, add_zero] at bottom
    linarith
  have pos := pow_pos hp.out.pos e
  have bound := PascalCut.corner pos lt hu edge bottom
  omega
