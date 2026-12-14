import OMAStatements.S_arxiv_1805_09126

open OMA.S_arxiv_1805_09126

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_09126.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n h u v i hh
    unfold perD perA
    field_simp [ne_of_gt hh]
    ring
  · intro N h u v i hh hN hi
    unfold bdD bdA
    by_cases h0 : i = 0
    · simp only [h0, if_true]
      field_simp [ne_of_gt hh]
      ring
    · by_cases hn : i = N
      · subst i
        simp only [h0, if_false, if_true]
        field_simp [ne_of_gt hh]
        ring
      · simp only [h0, hn, if_false]
        field_simp [ne_of_gt hh]
        ring
  · intro x j s c H
    by_contra! h
    have nonneg : ∀ k ∈ s, 0 ≤ c k * (x (j+k) - x j)^4 := by
      intro k hk
      by_cases hz : k = 0
      · simp [hz]
      · exact mul_nonneg (h k hk hz) (by positivity)
    have sum4 : ∑ k ∈ s, c k * (x (j+k) - x j)^4 = 0 := by
      simpa using H 4 (by norm_num)
    have term4 := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp sum4
    have sum2 : ∑ k ∈ s, c k * (x (j+k) - x j)^2 = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rcases mul_eq_zero.mp (term4 k hk) with hc | hd
      · simp [hc]
      · have hz : x (j+k) - x j = 0 := by
          by_contra hn
          exact (pow_ne_zero 4 hn) hd
        simp [hz]
    have ht : ∑ k ∈ s, c k * (x (j+k) - x j)^2 = 2 := by
      simpa using H 2 (by norm_num)
    linarith
