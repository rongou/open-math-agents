import OMAStatements.S_arxiv_2207_03926
namespace W2207
open MeasureTheory Filter Topology Set OMA.S_arxiv_2207_03926

noncomputable def G (t : ℝ) : ℝ := -Real.exp (-Real.exp t)

lemma hasDeriv (t : ℝ) : HasDerivAt G (lgumbelPDF t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -Real.exp s) (-Real.exp t) t := (Real.hasDerivAt_exp t).neg
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-Real.exp s))
      (Real.exp (-Real.exp t) * -Real.exp t) t := h1.exp
  have h3 : HasDerivAt (fun s : ℝ => -Real.exp (-Real.exp s))
      (-(Real.exp (-Real.exp t) * -Real.exp t)) t := h2.neg
  have e : lgumbelPDF t = -(Real.exp (-Real.exp t) * -Real.exp t) := by
    show Real.exp (t - Real.exp t) = _
    rw [sub_eq_add_neg, Real.exp_add]; ring
  rw [e]; exact h3

lemma pdf_nonneg (t : ℝ) : 0 ≤ lgumbelPDF t := (Real.exp_pos _).le

lemma G_top : Tendsto G atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => -Real.exp t) atTop atBot :=
    tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop
  have h2 := (Real.tendsto_exp_atBot.comp h1).neg
  rw [neg_zero] at h2
  exact h2

lemma G_bot : Tendsto G atBot (𝓝 (-1)) := by
  have h1 : Tendsto (fun t : ℝ => -Real.exp t) atBot (𝓝 (-0)) := Real.tendsto_exp_atBot.neg
  rw [neg_zero] at h1
  have h2 := ((Real.continuous_exp.tendsto 0).comp h1).neg
  rw [Real.exp_zero] at h2
  exact h2

lemma pdf_meas : Measurable lgumbelPDF := by
  unfold lgumbelPDF; fun_prop

lemma int_Ioi (x : ℝ) : IntegrableOn lgumbelPDF (Ioi x) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hasDeriv t) (fun t _ => pdf_nonneg t) G_top

lemma int_Iic (x : ℝ) : IntegrableOn lgumbelPDF (Iic x) := by
  refine Integrable.mono' (integrableOn_exp_Iic x) pdf_meas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall (fun t => ?_)
  rw [Real.norm_of_nonneg (pdf_nonneg t), lgumbelPDF]
  exact Real.exp_le_exp.mpr (by linarith [Real.exp_pos t])

lemma meas_of (s : Set ℝ) (hs : MeasurableSet s) (hi : IntegrableOn lgumbelPDF s) :
    lgumbel s = ENNReal.ofReal (∫ t in s, lgumbelPDF t) := by
  rw [lgumbel, withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall pdf_nonneg)).symm

lemma m_Ioi (x : ℝ) : lgumbel (Ioi x) = ENNReal.ofReal (Real.exp (-Real.exp x)) := by
  rw [meas_of _ measurableSet_Ioi (int_Ioi x),
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hasDeriv t) (int_Ioi x) G_top]
  simp [G]

lemma m_Iic (x : ℝ) : lgumbel (Iic x) = ENNReal.ofReal (lgumbelCDF x) := by
  rw [meas_of _ measurableSet_Iic (int_Iic x),
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hasDeriv t) (int_Iic x) G_bot]
  congr 1
  simp [G, lgumbelCDF]
  ring

lemma m_Ici (x : ℝ) : lgumbel (Ici x) = ENNReal.ofReal (Real.exp (-Real.exp x)) := by
  rw [← m_Ioi x]
  have hac : lgumbel ≪ volume := withDensity_absolutelyContinuous _ _
  exact measure_congr (Filter.EventuallyEq.symm (hac.ae_eq Ioi_ae_eq_Ici))

lemma prob : IsProbabilityMeasure lgumbel := by
  refine ⟨?_⟩
  have h : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := by
    ext t; simp
  rw [h, measure_union (by
    rw [Set.disjoint_left]; intro t h1 h2; exact absurd (mem_Ioi.mp h2) (not_lt.mpr (mem_Iic.mp h1)))
    measurableSet_Ioi, m_Iic, m_Ioi, lgumbelCDF,
    ← ENNReal.ofReal_add (by simp) (Real.exp_pos _).le]
  simp

end W2207

open MeasureTheory Filter Topology Set OMA.S_arxiv_2207_03926 W2207 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03926.main := by
  have := prob
  refine ⟨prob, m_Iic, m_Ici, ?_, ?_⟩
  · have : IsProbabilityMeasure (lgumbel.map Real.exp) :=
      Measure.isProbabilityMeasure_map Real.measurable_exp.aemeasurable
    have := ProbabilityTheory.isProbabilityMeasure_expMeasure (r := 1) one_pos
    apply Measure.ext_of_Iic
    intro a
    rw [Measure.map_apply Real.measurable_exp measurableSet_Iic,
      ← ProbabilityTheory.ofReal_cdf (ProbabilityTheory.expMeasure 1) a,
      ProbabilityTheory.cdf_expMeasure_eq one_pos]
    by_cases ha : 0 < a
    · have e : Real.exp ⁻¹' Iic a = Iic (Real.log a) := by
        ext t
        simp only [mem_preimage, mem_Iic]
        rw [← Real.exp_le_exp (x := t), Real.exp_log ha]
      rw [e, m_Iic, if_pos ha.le, lgumbelCDF, Real.exp_log ha, one_mul]
    · have ha' : a ≤ 0 := not_lt.mp ha
      have e : Real.exp ⁻¹' Iic a = ∅ := by
        ext t
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt ha' (Real.exp_pos t)
      rw [e, measure_empty]
      split_ifs with h0
      · have : a = 0 := le_antisymm ha' h0
        simp [this]
      · simp
  · intro x hx0 hx1
    have h1 : 0 < Real.log (1 / x) := Real.log_pos (by rw [lt_div_iff₀ hx0]; linarith)
    rw [lgumbelCDF, Real.exp_log h1, ← Real.log_inv, Real.exp_log (by positivity)]
    simp
