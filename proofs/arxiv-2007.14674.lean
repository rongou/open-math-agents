import OMAStatements.S_arxiv_2007_14674

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_14674.main := by
  intro A _ _ B C S t hS ht; dsimp
  have h1 : (t - (B + S)) * (t - (B - S)) = t * t - 2 * t * B - C + (S * B - B * S) := by noncomm_ring [hS, (ht B).eq.symm, (ht S).eq.symm]
  have h2 : (t - (B - S)) * (t - (B + S)) = t * t - 2 * t * B - C + (B * S - S * B) := by noncomm_ring [hS, (ht B).eq.symm, (ht S).eq.symm]
  refine ⟨?_, fun hBS => by rw [h1, h2, hBS.eq, sub_self, add_zero]; simp⟩
  have hsum : (t - (B + S)) * (t - (B - S)) + (t - (B - S)) * (t - (B + S)) = (2 : ℚ) • (t * t - 2 * t * B - C) := by
    rw [h1, h2, two_smul ℚ]; abel
  rw [hsum, smul_smul, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_smul]
