import OMAStatements.S_mo_481471

open OMA.S_mo_481471
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_481471.main := by
  intro Ω m P _ B F hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simpa [stop] using isStoppingTime_const F (1 : ℝ≥0)
  · intro a
    simpa [integrand] using adapted_const F a
  · intro a ω
    simp [stop]
  · intro ω
    simpa [stop] using continuous_const
  · intro ω
    simpa [integrand] using continuous_fst
  · intro a
    exact ⟨|a|, fun t ω => by simp [integrand]⟩
  · have hxB : ∀ᵐ ω ∂P, B 1 ω - B 0 ω ≠ 0 := by
      have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
      have hB1 : ∀ᵐ ω ∂P, B 1 ω ≠ 0 := by
        have hlaw := hB.toIsPreBrownianReal.hasLaw_eval 1
        refine (hlaw.ae_iff (by measurability : Measurable (fun x : ℝ => x ≠ 0))).2 ?_
        rw [ae_iff]
        rw [show {x : ℝ | ¬ x ≠ 0} = {0} by ext x; simp]
        exact @MeasureTheory.NullSingletonClass.measure_singleton ℝ _ (gaussianReal 0 1)
          (ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)) 0
      filter_upwards [hB0, hB1] with ω h0 h1
      simpa [h0] using h1
    have hbound : ∀ n : ℕ,
        (n : ℝ≥0∞) + 1 ≤ ∫⁻ ω, ⨆ a : ℝ, ENNReal.ofReal |terminal B a ω| ∂P := by
      intro n
      have hpoint : ∀ᵐ ω ∂P,
          (n : ℝ≥0∞) + 1 ≤ ⨆ a : ℝ, ENNReal.ofReal |terminal B a ω| := by
        filter_upwards [hxB] with ω hx
        have habs : |B 1 ω - B 0 ω| ≠ 0 := abs_ne_zero.mpr hx
        let a : ℝ := ((n : ℝ) + 1) / |B 1 ω - B 0 ω|
        have ha_nonneg : 0 ≤ a := div_nonneg (by positivity) (abs_nonneg _)
        have hterm_abs : |terminal B a ω| = (n : ℝ) + 1 := by
          simp only [terminal, integrand, stop]
          rw [abs_mul, abs_of_nonneg ha_nonneg]
          dsimp [a]
          field_simp [habs]
        rw [show (n : ℝ≥0∞) + 1 = ENNReal.ofReal ((n : ℝ) + 1) by
          rw [show (n : ℝ≥0∞) + 1 = ((n + 1 : ℕ) : ℝ≥0∞) by norm_num]
          rw [← ENNReal.ofReal_natCast (n + 1)]
          norm_num]
        rw [← hterm_abs]
        exact le_iSup (fun a : ℝ => ENNReal.ofReal |terminal B a ω|) a
      have := lintegral_mono_ae hpoint
      simpa [lintegral_const] using this
    have htop : (⊤ : ℝ≥0∞) ≤
        ∫⁻ ω, ⨆ a : ℝ, ENNReal.ofReal |terminal B a ω| ∂P := by
      rw [← ENNReal.iSup_natCast]
      exact iSup_le fun n =>
        (by simp : (n : ℝ≥0∞) ≤ (n : ℝ≥0∞) + 1).trans (hbound n)
    exact top_le_iff.mp htop
