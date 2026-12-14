import OMAStatements.S_oeis_a081760

open OMA.S_oeis_a081760 Metric

-- f z = 1/(1-z) maps the disc onto Re w > 1/2, so R f = sSup of an unbounded set = 0, hence
-- landau is at most 0 by Real.sInf_nonpos', while the Gamma quotient is positive.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a081760.main) := fun e => (e.symm.trans_le (Real.sInf_nonpos' ⟨0, ⟨fun z => (1 - z)⁻¹, (differentiableOn_id.const_sub 1).inv fun z hz h => by simp [D, ← sub_eq_zero.1 h] at hz, (((hasDerivAt_id' 0).const_sub 1).inv (by simp)).deriv.trans (by simp), (Real.sSup_of_not_bddAbove fun ⟨b, hb⟩ => (lt_add_one _).not_ge (le_trans (@hb (|b|+1) ⟨by positivity, (|b| + 2 : ℝ), fun w hw => by
    rw [mem_ball', dist_eq_norm] at hw
    have := (Complex.re_le_norm _).trans_lt hw
    simp at this
    have w0 : w ≠ 0 := by rintro rfl; norm_num at this
    refine ⟨(w - 1) / w, ?_, by field_simp; ring⟩
    rw [D, mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 w0)]
    exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) (by simp [Complex.normSq_apply]; linarith)⟩) (le_abs_self _))).symm⟩, le_rfl⟩)).not_gt (by positivity)

