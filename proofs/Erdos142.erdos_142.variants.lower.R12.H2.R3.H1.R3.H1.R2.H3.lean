import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R2

/-! Group the indices `2^m ≤ j < 2^(m+1)`: there are `2^m` of them, each weight `(j+1)^2` is at
most `4^(m+1)` and `d j ≤ d (2^m)` by antitonicity, so the partial sums are bounded by
`d 0 + 4 * ∑ 8^m d (2^m)`. -/

namespace OMA.ProverW31

theorem blk8 (d : ℕ → ℝ) (h0 : ∀ j, 0 ≤ d j) (hd : Antitone d)
    (hs : Summable (fun m : ℕ ↦ (8 : ℝ) ^ m * d (2 ^ m))) :
    Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ 2 * d j) := by
  set g : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ 2 * d j with hg
  have g0 : ∀ j, 0 ≤ g j := fun j => mul_nonneg (by positivity) (h0 j)
  set S := ∑' m, (8 : ℝ) ^ m * d (2 ^ m)
  have h8 : ∀ m : ℕ, (8 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 3 := by
    intro m; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hblock : ∀ m : ℕ, ∑ j ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), g j ≤
      4 * ((8 : ℝ) ^ m * d (2 ^ m)) := by
    intro m
    calc ∑ j ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), g j
        ≤ ∑ j ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ((2 : ℝ) ^ (m + 1)) ^ 2 * d (2 ^ m) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_Ico] at hj
          have h1n : j + 1 ≤ 2 ^ (m + 1) := hj.2
          have h1 : ((j : ℝ) + 1) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast h1n
          have h2 : d j ≤ d (2 ^ m) := hd hj.1
          have h3 : 0 ≤ (j : ℝ) + 1 := by positivity
          exact mul_le_mul (pow_le_pow_left₀ h3 h1 2) h2 (h0 j) (by positivity)
      _ = 4 * ((8 : ℝ) ^ m * d (2 ^ m)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have hc : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by rw [pow_succ]; omega
          rw [hc, h8]
          push_cast
          ring
  have hS : ∀ M, ∑ m ∈ Finset.range M, (8 : ℝ) ^ m * d (2 ^ m) ≤ S := fun M =>
    hs.sum_le_tsum _ (fun m _ => mul_nonneg (by positivity) (h0 _))
  have hsplit : ∀ M : ℕ, ∑ j ∈ Finset.range (2 ^ M), g j =
      d 0 + ∑ m ∈ Finset.range M, ∑ j ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), g j := by
    intro M
    induction M with
    | zero => simp [hg]
    | succ M ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      exact (Finset.sum_range_add_sum_Ico _
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M))).symm
  have hpart : ∀ M : ℕ, ∑ j ∈ Finset.range (2 ^ M), g j ≤ d 0 + 4 * S := by
    intro M
    rw [hsplit M]
    have h := Finset.sum_le_sum (fun m (_ : m ∈ Finset.range M) => hblock m)
    rw [← Finset.mul_sum] at h
    linarith [hS M]
  apply summable_of_sum_range_le (c := d 0 + 4 * S) g0
  intro n
  calc ∑ j ∈ Finset.range n, g j ≤ ∑ j ∈ Finset.range (2 ^ n), g j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_subset_range.mpr (Nat.lt_two_pow_self).le
        · intro j _ _; exact g0 j
    _ ≤ _ := hpart n

end OMA.ProverW31

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3_H1_R2.H3 := by
  intro d h0 hd hs
  refine OMA.ProverW31.blk8 d h0 hd ?_
  convert hs using 2 with m
  rw [pow_mul]; norm_num
