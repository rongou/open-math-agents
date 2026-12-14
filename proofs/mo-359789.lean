import OMAStatements.S_mo_359789

open OMA.S_mo_359789

theorem OMA.solution : type_of% @OMA.S_mo_359789.main := by
  refine ⟨?_, ?_, ?_⟩
  · have hint : (∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, -Real.sin θ) =
        -(4 * Real.pi) := by
      have hinner : (∫ θ in (0 : ℝ)..Real.pi, -Real.sin θ) = -2 := by
        rw [intervalIntegral.integral_neg, integral_sin, Real.cos_zero, Real.cos_pi]
        norm_num
      simp_rw [hinner]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    exact ⟨hint, by rw [hint]; linarith [Real.pi_pos]⟩
  · intro z hz
    have hdenom_pos : 0 < ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
      by_contra hle
      push_neg at hle
      have h1 : ‖z.1‖ = 0 := by nlinarith [norm_nonneg z.1, norm_nonneg z.2]
      have h2 : ‖z.2‖ = 0 := by nlinarith [norm_nonneg z.1, norm_nonneg z.2]
      apply hz
      ext
      · exact norm_eq_zero.mp h1
      · exact norm_eq_zero.mp h2
    constructor
    · simp only [hopfMap, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg hdenom_pos.le]
      field_simp [hdenom_pos.ne']
      ring
    · intro lam hlam
      have hlam_pos : 0 < ‖lam‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlam)
      have hlam_c : (‖lam‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hlam_pos.ne'
      have hmul_conj : lam * starRingEnd ℂ lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [hopfMap, norm_mul, mul_pow]
      ext
      · dsimp only
        rw [map_mul]
        have hnum : (2 : ℂ) * (lam * z.1) * (starRingEnd ℂ lam * starRingEnd ℂ z.2) =
            ((‖lam‖ ^ 2 : ℝ) : ℂ) * ((2 : ℂ) * z.1 * starRingEnd ℂ z.2) := by
          rw [← hmul_conj]; ring
        have hden : ((‖lam‖ ^ 2 * ‖z.1‖ ^ 2 + ‖lam‖ ^ 2 * ‖z.2‖ ^ 2 : ℝ) : ℂ) =
            ((‖lam‖ ^ 2 : ℝ) : ℂ) * ((‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hnum, hden, mul_div_mul_left _ _ (by exact_mod_cast hlam_pos.ne')]
      · dsimp only
        have hnum : ‖lam‖ ^ 2 * ‖z.1‖ ^ 2 - ‖lam‖ ^ 2 * ‖z.2‖ ^ 2 =
            ‖lam‖ ^ 2 * (‖z.1‖ ^ 2 - ‖z.2‖ ^ 2) := by ring
        have hden : ‖lam‖ ^ 2 * ‖z.1‖ ^ 2 + ‖lam‖ ^ 2 * ‖z.2‖ ^ 2 =
            ‖lam‖ ^ 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by ring
        rw [hnum, hden, mul_div_mul_left _ _ hlam_pos.ne']
  · rintro ⟨H, hH_cont, hH_eq⟩
    have h1 : Filter.Tendsto (fun t : ℝ => H ((t : ℂ), 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (H 0)) := by
      have hpath : Continuous (fun t : ℝ => ((t : ℂ), (0 : ℂ))) :=
        Complex.continuous_ofReal.prodMk continuous_const
      have h0 : (((0 : ℝ) : ℂ), (0 : ℂ)) = (0 : ℂ × ℂ) := by simp
      have ht := ((hH_cont.comp hpath).continuousAt (x := (0 : ℝ))).tendsto
      dsimp only [Function.comp_def] at ht
      rw [h0] at ht
      exact tendsto_nhdsWithin_of_tendsto_nhds ht
    have h1_val : Filter.Tendsto (fun t : ℝ => H ((t : ℂ), 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℂ), (1 : ℝ))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      have hne : ((t : ℂ), (0 : ℂ)) ≠ 0 := by
        intro h
        have := congr_arg Prod.fst h
        simp [ht0.ne'] at this
      rw [hH_eq _ hne]
      simp only [hopfMap, map_zero, mul_zero, zero_div, norm_zero, sq, zero_mul, sub_zero, add_zero,
        Complex.norm_real, Real.norm_of_nonneg ht0.le]
      rw [div_self (mul_pos ht0 ht0).ne']
    have h2 : Filter.Tendsto (fun t : ℝ => H (0, (t : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (H 0)) := by
      have hpath : Continuous (fun t : ℝ => ((0 : ℂ), (t : ℂ))) :=
        continuous_const.prodMk Complex.continuous_ofReal
      have h0 : ((0 : ℂ), ((0 : ℝ) : ℂ)) = (0 : ℂ × ℂ) := by simp
      have ht := ((hH_cont.comp hpath).continuousAt (x := (0 : ℝ))).tendsto
      dsimp only [Function.comp_def] at ht
      rw [h0] at ht
      exact tendsto_nhdsWithin_of_tendsto_nhds ht
    have h2_val : Filter.Tendsto (fun t : ℝ => H (0, (t : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℂ), (-1 : ℝ))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      have hne : ((0 : ℂ), (t : ℂ)) ≠ 0 := by
        intro h
        have := congr_arg Prod.snd h
        simp [ht0.ne'] at this
      rw [hH_eq _ hne]
      simp only [hopfMap, mul_zero, zero_mul, zero_div, norm_zero, sq, zero_sub, zero_add,
        Complex.norm_real, Real.norm_of_nonneg ht0.le]
      rw [neg_div, div_self (mul_pos ht0 ht0).ne']
    have heq1 : H 0 = ((0 : ℂ), (1 : ℝ)) := tendsto_nhds_unique h1 h1_val
    have heq2 : H 0 = ((0 : ℂ), (-1 : ℝ)) := tendsto_nhds_unique h2 h2_val
    have hcontra : (1 : ℝ) = -1 := congr_arg Prod.snd (heq1.symm.trans heq2)
    norm_num at hcontra
