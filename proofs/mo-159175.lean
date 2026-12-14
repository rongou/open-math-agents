import OMAStatements.S_mo_159175

theorem OMA.solution : type_of% @OMA.S_mo_159175.main := by
  intro n ε hε
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsq2
  have hε_ne : ε ≠ 0 := ne_of_gt hε
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨{
    toFun := fun z =>
      ⟨(fun k => (Real.sqrt 2 / ε) * (z.1 k).re, fun k => (Real.sqrt 2 / ε) * (z.1 k).im), by
        have hsum_sq := z.2.1
        have hsum_norm := z.2.2
        have hre : ∑ k : Fin (n + 1), ((z.1 k).re ^ 2 - (z.1 k).im ^ 2) = 0 := by
          have h := congr_arg Complex.re hsum_sq
          rw [Complex.re_sum, Complex.zero_re] at h
          refine Eq.trans ?_ h
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [sq, Complex.mul_re]
        have him : ∑ k : Fin (n + 1), (2 * ((z.1 k).re * (z.1 k).im)) = 0 := by
          have h := congr_arg Complex.im hsum_sq
          rw [Complex.im_sum, Complex.zero_im] at h
          refine Eq.trans ?_ h
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [sq, Complex.mul_im]
          ring
        have hnorm : ∑ k : Fin (n + 1), ((z.1 k).re ^ 2 + (z.1 k).im ^ 2) = ε ^ 2 := by
          refine Eq.trans ?_ hsum_norm
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.sq_norm, Complex.normSq_apply]
          ring
        have hre_sum : ∑ k : Fin (n + 1), (z.1 k).re ^ 2 = ε ^ 2 / 2 := by
          have hadd : (∑ k : Fin (n + 1), (z.1 k).re ^ 2) + (∑ k : Fin (n + 1), (z.1 k).im ^ 2) = ε ^ 2 := by
            rw [← Finset.sum_add_distrib]
            exact hnorm
          have hsub : (∑ k : Fin (n + 1), (z.1 k).re ^ 2) - (∑ k : Fin (n + 1), (z.1 k).im ^ 2) = 0 := by
            rw [← Finset.sum_sub_distrib]
            exact hre
          linarith
        have him_sum : ∑ k : Fin (n + 1), (z.1 k).im ^ 2 = ε ^ 2 / 2 := by
          have hadd : (∑ k : Fin (n + 1), (z.1 k).re ^ 2) + (∑ k : Fin (n + 1), (z.1 k).im ^ 2) = ε ^ 2 := by
            rw [← Finset.sum_add_distrib]
            exact hnorm
          linarith
        have hdot : ∑ k : Fin (n + 1), (z.1 k).re * (z.1 k).im = 0 := by
          rw [← Finset.mul_sum] at him
          linarith
        refine ⟨?_, ?_, ?_⟩
        · have : ∑ k : Fin (n + 1), ((Real.sqrt 2 / ε) * (z.1 k).re) ^ 2 =
              (Real.sqrt 2 / ε) ^ 2 * ∑ k : Fin (n + 1), (z.1 k).re ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [this, hre_sum, div_pow, hsq2_sq]
          field_simp [hε_ne]
        · have : ∑ k : Fin (n + 1), ((Real.sqrt 2 / ε) * (z.1 k).im) ^ 2 =
              (Real.sqrt 2 / ε) ^ 2 * ∑ k : Fin (n + 1), (z.1 k).im ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [this, him_sum, div_pow, hsq2_sq]
          field_simp [hε_ne]
        · have : ∑ k : Fin (n + 1), ((Real.sqrt 2 / ε) * (z.1 k).re) * ((Real.sqrt 2 / ε) * (z.1 k).im) =
              (Real.sqrt 2 / ε) ^ 2 * ∑ k : Fin (n + 1), (z.1 k).re * (z.1 k).im := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [this, hdot, mul_zero]⟩
    invFun := fun p =>
      ⟨fun k => (((ε / Real.sqrt 2) * p.1.1 k : ℝ) : ℂ) + (((ε / Real.sqrt 2) * p.1.2 k : ℝ) : ℂ) * Complex.I, by
        have hu := p.2.1
        have hv := p.2.2.1
        have huv := p.2.2.2
        refine ⟨?_, ?_⟩
        · apply Complex.ext
          · rw [Complex.re_sum, Complex.zero_re]
            have : ∑ k : Fin (n + 1),
                (((((ε / Real.sqrt 2) * p.1.1 k : ℝ) : ℂ) + (((ε / Real.sqrt 2) * p.1.2 k : ℝ) : ℂ) * Complex.I) ^ 2).re =
                (ε / Real.sqrt 2) ^ 2 * ((∑ k : Fin (n + 1), (p.1.1 k) ^ 2) - (∑ k : Fin (n + 1), (p.1.2 k) ^ 2)) := by
              rw [← Finset.sum_sub_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp [sq, Complex.mul_re]
              ring
            rw [this, hu, hv, sub_self, mul_zero]
          · rw [Complex.im_sum, Complex.zero_im]
            have : ∑ k : Fin (n + 1),
                (((((ε / Real.sqrt 2) * p.1.1 k : ℝ) : ℂ) + (((ε / Real.sqrt 2) * p.1.2 k : ℝ) : ℂ) * Complex.I) ^ 2).im =
                2 * (ε / Real.sqrt 2) ^ 2 * ∑ k : Fin (n + 1), p.1.1 k * p.1.2 k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              simp [sq, Complex.mul_im]
              ring
            rw [this, huv, mul_zero]
        · have : ∑ k : Fin (n + 1),
              ‖((((ε / Real.sqrt 2) * p.1.1 k : ℝ) : ℂ) + (((ε / Real.sqrt 2) * p.1.2 k : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
              (ε / Real.sqrt 2) ^ 2 * ((∑ k : Fin (n + 1), (p.1.1 k) ^ 2) + (∑ k : Fin (n + 1), (p.1.2 k) ^ 2)) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp
            ring
          rw [this, hu, hv, div_pow, hsq2_sq]
          field_simp
          norm_num⟩
    left_inv := fun z => by
      apply Subtype.ext
      funext k
      apply Complex.ext
      · simp
        field_simp [hε_ne, hsq2_ne]
      · simp
        field_simp [hε_ne, hsq2_ne]
    right_inv := fun p => by
      ext k
      · simp
        field_simp [hε_ne, hsq2_ne]
      · simp
        field_simp [hε_ne, hsq2_ne]
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.prodMk ?_ ?_
      · refine continuous_pi fun k => ?_
        exact continuous_const.mul (Complex.continuous_re.comp ((continuous_apply k).comp continuous_subtype_val))
      · refine continuous_pi fun k => ?_
        exact continuous_const.mul (Complex.continuous_im.comp ((continuous_apply k).comp continuous_subtype_val))
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun k => ?_
      refine Continuous.add ?_ ?_
      · exact Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_apply k).comp (continuous_fst.comp continuous_subtype_val)))
      · exact (Complex.continuous_ofReal.comp (continuous_const.mul ((continuous_apply k).comp (continuous_snd.comp continuous_subtype_val)))).mul continuous_const
  }⟩
