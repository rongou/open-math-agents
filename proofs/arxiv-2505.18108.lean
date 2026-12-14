import OMAStatements.S_arxiv_2505_18108

open OMA.S_arxiv_2505_18108

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_18108.main := by
  intro R _ l N u x y d w c
  refine ⟨?_, ?_⟩
  · dsimp only [adoIdeal]
    apply iInf_mono
    intro m
    apply sup_le_sup_left
    apply Ideal.span_singleton_le_span_singleton.mpr
    exact Polynomial.eval₂_dvd (Int.castRingHom R) (d : R)
      (Polynomial.cyclotomic.dvd_X_pow_sub_one (2 * m.val) ℤ)
  · apply Ideal.Quotient.factor_surjective
