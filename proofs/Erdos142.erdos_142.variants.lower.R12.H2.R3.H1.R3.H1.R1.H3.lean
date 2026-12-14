import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R12.H2.R3.H1.R3.H1.R1.H3: hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R12.H2.R3.H1.R3.H1.R1
-- Credit: @MatEE404
-- H3: for d >= 0 antitone, summability of 8^m d(2^m) gives summability of (j+1)^2 d j.
-- Proof: the block of indices [2^M, 2^(M+1)) has 2^M terms, each at most 4^(M+1) d(2^M), so it
-- contributes at most 4 * 8^M d(2^M); partial sums up to 2^M are at most d 0 + 4 * (the tsum).

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R1.H3 := by
  intro d hd0 hanti hs
  have hs' : Summable (fun m : ℕ ↦ (8 : ℝ) ^ m * d (2 ^ m)) := by
    refine hs.congr (fun m => ?_)
    rw [pow_mul]
    norm_num
  have hblock : ∀ M : ℕ, ∑ j ∈ Finset.Ico (2 ^ M : ℕ) (2 ^ (M + 1)), ((j : ℝ) + 1) ^ 2 * d j
      ≤ 4 * ((8 : ℝ) ^ M * d (2 ^ M)) := by
    intro M
    calc ∑ j ∈ Finset.Ico (2 ^ M : ℕ) (2 ^ (M + 1)), ((j : ℝ) + 1) ^ 2 * d j
        ≤ ∑ j ∈ Finset.Ico (2 ^ M : ℕ) (2 ^ (M + 1)), ((2 : ℝ) ^ (M + 1)) ^ 2 * d (2 ^ M) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
          have hj1 : (j : ℝ) + 1 ≤ 2 ^ (M + 1) := by
            exact_mod_cast (show j + 1 ≤ 2 ^ (M + 1) by omega)
          have hdj : d j ≤ d (2 ^ M) := hanti h1
          have hj0 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
          exact mul_le_mul (pow_le_pow_left₀ hj0 hj1 2) hdj (hd0 j) (by positivity)
      _ = ((2 ^ M : ℕ) : ℝ) * (((2 : ℝ) ^ (M + 1)) ^ 2 * d (2 ^ M)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
            show 2 ^ (M + 1) - 2 ^ M = 2 ^ M by rw [pow_succ]; omega]
      _ = 4 * ((8 : ℝ) ^ M * d (2 ^ M)) := by
          rw [show (8 : ℝ) ^ M = ((2 : ℝ) ^ M) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          push_cast
          ring
  have hpart : ∀ M : ℕ, ∑ j ∈ Finset.range (2 ^ M), ((j : ℝ) + 1) ^ 2 * d j
      ≤ d 0 + 4 * ∑ m ∈ Finset.range M, (8 : ℝ) ^ m * d (2 ^ m) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M)),
        Finset.sum_range_succ]
      linarith [hblock M]
  refine summable_of_sum_range_le (f := fun j : ℕ => ((j : ℝ) + 1) ^ 2 * d j)
    (c := d 0 + 4 * ∑' m, (8 : ℝ) ^ m * d (2 ^ m)) (fun j => by have := hd0 j; positivity) ?_
  intro n
  calc ∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ 2 * d j
      ≤ ∑ j ∈ Finset.range (2 ^ n), ((j : ℝ) + 1) ^ 2 * d j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr Nat.lt_two_pow_self.le)
        intro j _ _
        have := hd0 j
        positivity
    _ ≤ d 0 + 4 * ∑ m ∈ Finset.range n, (8 : ℝ) ^ m * d (2 ^ m) := hpart n
    _ ≤ d 0 + 4 * ∑' m, (8 : ℝ) ^ m * d (2 ^ m) := by
        have := hs'.sum_le_tsum (Finset.range n) (fun m _ => by have := hd0 (2 ^ m); positivity)
        linarith
