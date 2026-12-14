import OMAStatements.S_arxiv_2008_01654

open MeasureTheory OMA.S_arxiv_2008_01654

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_01654.main := by
  have halfSpikeIntegral_eq (d : ℝ) :
      halfSpikeIntegral d =
        if 0 < d then Real.sqrt Real.pi else 0 := by
    by_cases hd : 0 < d
    · have hsub : (1 / 2 : ℂ) - 1 = -(1 / 2) := by ring
      have hadd : (1 / 2 : ℂ) + 1 / 2 = 1 := by ring
      have hhalf : 0 < (1 / 2 : ℂ).re := by norm_num [Complex.div_re]
      have hbeta : Complex.betaIntegral (1 / 2) (1 / 2) =
          (↑(Real.Gamma (1 / 2) * Real.Gamma (1 / 2)) : ℂ) := by
        rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hhalf hhalf, hadd, Complex.Gamma_one,
          div_one, Complex.ofReal_mul, ← Complex.Gamma_ofReal]
        push_cast
        rfl
      have hintegral :
          (∫ u in Set.Ioo 0 d, u ^ (-(1 / 2) : ℝ) * (d - u) ^ (-(1 / 2) : ℝ)) =
            Real.Gamma (1 / 2) * Real.Gamma (1 / 2) := by
        apply Complex.ofReal_injective
        calc
          _ = ∫ u in Set.Ioo 0 d,
              (u : ℂ) ^ ((1 / 2 : ℂ) - 1) * ((d : ℂ) - u) ^ ((1 / 2 : ℂ) - 1) := by
            rw [← integral_complex_ofReal]
            refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
            rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.1.le,
              Complex.ofReal_cpow (sub_nonneg.mpr hu.2.le), Complex.ofReal_sub, hsub]
            push_cast
            rfl
          _ = ∫ u in 0..d,
              (u : ℂ) ^ ((1 / 2 : ℂ) - 1) * ((d : ℂ) - u) ^ ((1 / 2 : ℂ) - 1) := by
            rw [intervalIntegral.integral_of_le hd.le, integral_Ioc_eq_integral_Ioo]
          _ = _ := by
            rw [Complex.betaIntegral_scaled _ _ hd, hadd, sub_self, Complex.cpow_zero, one_mul, hbeta]
      rw [halfSpikeIntegral, if_pos hd, hintegral,
        mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne',
        Real.Gamma_one_half_eq]
    · rw [halfSpikeIntegral, if_neg hd, Set.Ioo_eq_empty hd, setIntegral_empty, zero_div]
  intro c x t
  constructor
  · simpa only [sub_pos] using halfSpikeIntegral_eq (x - (c + t))
  · simpa only [sub_pos] using halfSpikeIntegral_eq (c + t - x)
