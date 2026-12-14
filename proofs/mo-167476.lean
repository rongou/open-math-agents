import OMAStatements.S_mo_167476

open OMA.S_mo_167476 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_167476.main := by
  intro ν _ M a c ha hc hM
  have hn_cont : Continuous (fun p : ℝ × ℝ => noise a c (p.1 - p.2)) := by
    unfold noise; fun_prop
  have hm_meas : Measurable (fun w => marginal ν a c w) := by
    unfold marginal
    exact (StronglyMeasurable.integral_prod_right'
      (f := fun p : ℝ × ℝ => noise a c (p.1 - p.2)) hn_cont.stronglyMeasurable).measurable
  have hn_nonneg : ∀ t, 0 ≤ noise a c t := fun t => by unfold noise; positivity
  have hn_le : ∀ t, noise a c t ≤ c := fun t => by
    unfold noise
    have : Real.exp (-(a * t ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
    nlinarith
  set B : ℝ → ℝ := fun w => c * Real.exp (a * M ^ 2) * Real.exp (-(a / 2) * w ^ 2) with hB
  have hB_int : Integrable B volume :=
    (integrable_exp_neg_mul_sq (by linarith : (0:ℝ) < a / 2)).const_mul _
  have hnB : ∀ w x, |x| ≤ M → noise a c (w - x) ≤ B w := by
    intro w x hx
    have hx2 : x ^ 2 ≤ M ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rwa [sq_abs] at this
    simp only [hB, noise]
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ha.le (sq_nonneg (w - 2 * x)), mul_le_mul_of_nonneg_left hx2 ha.le]
  have hn_int : ∀ w, Integrable (fun x => noise a c (w - x)) ν := by
    intro w
    refine Integrable.of_bound ?_ c (Filter.Eventually.of_forall fun x => ?_)
    · exact (hn_cont.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (hn_nonneg _)]; exact hn_le _
  refine Integrable.mono' hB_int ?_ (Filter.Eventually.of_forall fun w => ?_)
  · apply StronglyMeasurable.aestronglyMeasurable
    apply StronglyMeasurable.integral_prod_right'
      (f := fun p : ℝ × ℝ => (noise a c (p.1 - p.2) / marginal ν a c p.1) ^ 2 * marginal ν a c p.1)
    apply Measurable.stronglyMeasurable
    have h1 : Measurable (fun p : ℝ × ℝ => noise a c (p.1 - p.2)) := hn_cont.measurable
    have h2 : Measurable (fun p : ℝ × ℝ => marginal ν a c p.1) := hm_meas.comp measurable_fst
    exact ((h1.div h2).pow_const 2).mul h2
  · have hm0 : 0 ≤ marginal ν a c w := integral_nonneg fun x => hn_nonneg _
    have hF0 : 0 ≤ ∫ x, (noise a c (w - x) / marginal ν a c w) ^ 2 * marginal ν a c w ∂ν :=
      integral_nonneg fun x => by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hF0]
    rcases hm0.lt_or_eq with hmpos | hmz
    · have key : ∫ x, (noise a c (w - x) / marginal ν a c w) ^ 2 * marginal ν a c w ∂ν ≤
          ∫ x, noise a c (w - x) * (B w / marginal ν a c w) ∂ν := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
          ((hn_int w).mul_const _)
        filter_upwards [hM] with x hx
        have e : (noise a c (w - x) / marginal ν a c w) ^ 2 * marginal ν a c w =
            noise a c (w - x) * (noise a c (w - x) / marginal ν a c w) := by
          field_simp
        rw [e]
        apply mul_le_mul_of_nonneg_left _ (hn_nonneg _)
        exact div_le_div_of_nonneg_right (hnB w x hx) hm0
      rw [integral_mul_const (B w / marginal ν a c w)] at key
      have : (∫ x, noise a c (w - x) ∂ν) = marginal ν a c w := rfl
      rw [this, mul_div_cancel₀ _ hmpos.ne'] at key
      exact key
    · rw [← hmz]; simp only [div_zero, mul_zero, integral_zero]
      have := hB_int; simp only [hB]; positivity
