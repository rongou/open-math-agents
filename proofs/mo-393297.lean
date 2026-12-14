import OMAStatements.S_mo_393297

open OMA.S_mo_393297

namespace OMA.P_mo_393297

open MeasureTheory Set

lemma ess_le (φ : ℝ → ℝ) (C : ℝ) (h : ∀ t, |φ t| ≤ C) :
    eLpNormEssSup φ (volume.restrict (Ioo (0 : ℝ) 4)) ≤ ENNReal.ofReal C :=
  eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun t => by
    simpa [Real.norm_eq_abs] using h t)

lemma ess_le' (φ : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ t, |φ t| ≤ C) :
    (eLpNormEssSup φ (volume.restrict (Ioo (0 : ℝ) 4))).toReal ≤ C :=
  ENNReal.toReal_le_of_le_ofReal hC (ess_le φ C h)

lemma ess_ge (φ : ℝ → ℝ) (C : ℝ) (h : ∀ t, |φ t| ≤ C)
    (hlow : ∀ t ∈ Ioo (2 : ℝ) 3, 1 ≤ φ t) :
    1 ≤ (eLpNormEssSup φ (volume.restrict (Ioo (0 : ℝ) 4))).toReal := by
  have hfin : eLpNormEssSup φ (volume.restrict (Ioo (0 : ℝ) 4)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ess_le φ C h)
  have key : (1 : ENNReal) ≤ eLpNormEssSup φ (volume.restrict (Ioo (0 : ℝ) 4)) := by
    by_contra hlt
    push Not at hlt
    have hae := (ae_le_eLpNormEssSup (f := φ) (μ := volume.restrict (Ioo (0 : ℝ) 4)))
    have h0 : volume.restrict (Ioo (0 : ℝ) 4) (Ioo (2 : ℝ) 3) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae] with t ht hmem
      have h1 := hlow t hmem
      have : (1 : ENNReal) ≤ ‖φ t‖ₑ := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (h1.trans (le_abs_self _))
      exact absurd (lt_of_le_of_lt (this.trans ht) hlt) (lt_irrefl _)
    rw [Measure.restrict_apply measurableSet_Ioo] at h0
    have hs : Ioo (2 : ℝ) 3 ∩ Ioo 0 4 = Ioo 2 3 := by
      apply inter_eq_left.mpr
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hs, Real.volume_Ioo] at h0
    norm_num at h0
  have := ENNReal.toReal_mono hfin key
  simpa using this

lemma st_sq_le (x : ℝ) : |Real.smoothTransition x| ≤ 1 := by
  rw [abs_le]
  exact ⟨by linarith [Real.smoothTransition.nonneg x], Real.smoothTransition.le_one x⟩

end OMA.P_mo_393297

open MeasureTheory Set OMA.P_mo_393297 in
theorem OMA.solution : type_of% @OMA.S_mo_393297.main := by
  refine ⟨fun t x => Real.smoothTransition (t - x), fun t _ => Real.smoothTransition t / 2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_snd)
  · exact (Real.smoothTransition.contDiff.comp contDiff_fst).div_const _
  · intro t _ x _
    simp only
    rw [deriv_comp_sub_const (f := Real.smoothTransition),
      deriv_comp_const_sub (f := Real.smoothTransition)]
    ring
  · intro t _
    ring
  · intro x hx
    exact Real.smoothTransition.zero_of_nonpos (by linarith [hx.1])
  · intro M hM
    have st0 := Real.smoothTransition.nonneg
    have st1 := Real.smoothTransition.le_one
    -- bounds on v
    have hsv : ∀ t, spaceL2 (fun t _ => Real.smoothTransition t / 2) t
        = |Real.smoothTransition t / 2| := by
      intro t
      simp [spaceL2, Real.sqrt_sq_eq_abs]
    have hTv : timeLInfSpaceL2 (fun t _ => Real.smoothTransition t / 2) ≤ 1 / 2 := by
      apply ess_le' _ _ (by norm_num)
      intro t
      rw [hsv, abs_abs, abs_div, abs_of_nonneg (st0 t)]
      norm_num
      linarith [st1 t]
    have hBv : boundaryL2 (fun t _ => Real.smoothTransition t / 2) ≤ 1 := by
      unfold boundaryL2
      rw [Real.sqrt_le_one]
      calc (∫ t in (0 : ℝ)..4, (Real.smoothTransition t / 2) ^ 2)
          ≤ ∫ t in (0 : ℝ)..4, (1 / 4 : ℝ) := by
            apply intervalIntegral.integral_mono_on (by norm_num)
            · exact ((Real.smoothTransition.continuous.div_const 2).pow 2).intervalIntegrable _ _
            · exact intervalIntegrable_const
            · intro t _
              have := st0 t
              have := st1 t
              nlinarith
        _ = 1 := by norm_num
    -- bounds on y
    have hsy_le : ∀ t, |spaceL2 (fun t x => Real.smoothTransition (t - x)) t| ≤ 1 := by
      intro t
      unfold spaceL2
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
      calc (∫ x in (0 : ℝ)..1, (Real.smoothTransition (t - x)) ^ 2)
          ≤ ∫ x in (0 : ℝ)..1, (1 : ℝ) := by
            apply intervalIntegral.integral_mono_on (by norm_num)
            · exact ((Real.smoothTransition.continuous.comp
                (continuous_const.sub continuous_id)).pow 2).intervalIntegrable _ _
            · exact intervalIntegrable_const
            · intro x _
              have := st0 (t - x)
              have := st1 (t - x)
              nlinarith
        _ = 1 := by norm_num
    have hsy_ge : ∀ t ∈ Ioo (2 : ℝ) 3,
        1 ≤ spaceL2 (fun t x => Real.smoothTransition (t - x)) t := by
      intro t ht
      unfold spaceL2
      have : (∫ x in (0 : ℝ)..1, (Real.smoothTransition (t - x)) ^ 2)
          = ∫ x in (0 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num)] at hx
        simp only
        rw [Real.smoothTransition.one_of_one_le (by linarith [hx.2, ht.1])]
        norm_num
      rw [this]
      norm_num
    have hTy : 1 ≤ timeLInfSpaceL2 (fun t x => Real.smoothTransition (t - x)) :=
      ess_ge _ 1 hsy_le hsy_ge
    have hBy : 1 ≤ boundaryL2 (fun t x => Real.smoothTransition (t - x)) := by
      unfold boundaryL2
      rw [Real.one_le_sqrt]
      calc (1 : ℝ) ≤ ∫ t in (2 : ℝ)..4, (Real.smoothTransition (t - 1)) ^ 2 := by
            have : (∫ t in (2 : ℝ)..4, (Real.smoothTransition (t - 1)) ^ 2)
                = ∫ t in (2 : ℝ)..4, (1 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro x hx
              rw [uIcc_of_le (by norm_num)] at hx
              simp only
              rw [Real.smoothTransition.one_of_one_le (by linarith [hx.1])]
              norm_num
            rw [this]
            norm_num
        _ ≤ ∫ t in (0 : ℝ)..4, (Real.smoothTransition (t - 1)) ^ 2 := by
            apply intervalIntegral.integral_mono_interval (by norm_num) (by norm_num) le_rfl
            · exact Filter.Eventually.of_forall fun t => sq_nonneg _
            · exact ((Real.smoothTransition.continuous.comp
                (continuous_id.sub continuous_const)).pow 2).intervalIntegrable _ _
    have hTv0 : 0 ≤ timeLInfSpaceL2 (fun t _ => Real.smoothTransition t / 2) :=
      ENNReal.toReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hBv hM.le, mul_le_mul_of_nonneg_left hBy hM.le]
