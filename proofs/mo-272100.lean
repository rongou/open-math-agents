import OMAStatements.S_mo_272100

open OMA.S_mo_272100 Filter

private lemma arsinh_sqrt_eq {x : ℝ} (hx : 0 < x) :
    Real.arsinh (Real.sqrt x) =
      (1 / 2 : ℝ) * Real.log x + Real.log (1 + Real.sqrt (x⁻¹ + 1)) := by
  rw [Real.arsinh]
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h1 : 1 + Real.sqrt x ^ 2 = x * (x⁻¹ + 1) := by
    rw [hsq]
    field_simp
  have h2 : Real.sqrt (1 + Real.sqrt x ^ 2) = Real.sqrt x * Real.sqrt (x⁻¹ + 1) := by
    rw [h1, Real.sqrt_mul hx.le]
  have h3 : Real.sqrt x + Real.sqrt (1 + Real.sqrt x ^ 2) =
      Real.sqrt x * (1 + Real.sqrt (x⁻¹ + 1)) := by
    rw [h2]
    ring
  rw [h3]
  have hpos1 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hpos2 : 1 + Real.sqrt (x⁻¹ + 1) ≠ 0 := by positivity
  rw [Real.log_mul hpos1 hpos2, Real.log_sqrt hx.le]
  ring

private lemma tendsto_sqrt_inv_add_one :
    Tendsto (fun x : ℝ => Real.sqrt (x⁻¹ + 1)) atTop (nhds 1) := by
  have h1 : Tendsto (fun x : ℝ => x⁻¹ + 1) atTop (nhds (0 + 1)) :=
    tendsto_inv_atTop_zero.add tendsto_const_nhds
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp (by simpa using h1)

private lemma tendsto_term1 :
    Tendsto (fun x : ℝ => (Real.sqrt (x⁻¹ + 1) - 1) * ((1 / 2 : ℝ) * Real.log x))
      atTop (nhds 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa [Real.rpow_neg_one, div_eq_mul_inv] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hupper : Tendsto (fun x : ℝ => (1 / 2 : ℝ) * (Real.log x / x)) atTop (nhds 0) := by
    simpa using hlog.const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hsq_ge : 1 ≤ Real.sqrt (x⁻¹ + 1) := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      have : 0 ≤ x⁻¹ := inv_nonneg.mpr (by linarith)
      linarith
    nlinarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hsq_le : Real.sqrt (x⁻¹ + 1) - 1 ≤ x⁻¹ := by
      have hsq_ge : 1 ≤ Real.sqrt (x⁻¹ + 1) := by
        rw [← Real.sqrt_one]
        apply Real.sqrt_le_sqrt
        have : 0 ≤ x⁻¹ := inv_nonneg.mpr hx_pos.le
        linarith
      have hdiff : (Real.sqrt (x⁻¹ + 1) - 1) * (Real.sqrt (x⁻¹ + 1) + 1) = x⁻¹ := by
        have hsq : Real.sqrt (x⁻¹ + 1) ^ 2 = x⁻¹ + 1 := Real.sq_sqrt (by positivity)
        nlinarith
      nlinarith
    have hmul : (Real.sqrt (x⁻¹ + 1) - 1) * ((1 / 2 : ℝ) * Real.log x) ≤
        x⁻¹ * ((1 / 2 : ℝ) * Real.log x) := by
      exact mul_le_mul_of_nonneg_right hsq_le (by linarith)
    calc (Real.sqrt (x⁻¹ + 1) - 1) * ((1 / 2 : ℝ) * Real.log x)
        ≤ x⁻¹ * ((1 / 2 : ℝ) * Real.log x) := hmul
      _ = (1 / 2 : ℝ) * (Real.log x / x) := by ring

private lemma tendsto_term2 :
    Tendsto (fun x : ℝ => Real.sqrt (x⁻¹ + 1) * Real.log (1 + Real.sqrt (x⁻¹ + 1)) - Real.log 2)
      atTop (nhds 0) := by
  have hsq := tendsto_sqrt_inv_add_one
  have hadd : Tendsto (fun x : ℝ => 1 + Real.sqrt (x⁻¹ + 1)) atTop (nhds 2) := by
    have := tendsto_const_nhds (x := (1 : ℝ)).add hsq
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using this
  have hlog : Tendsto (fun x : ℝ => Real.log (1 + Real.sqrt (x⁻¹ + 1))) atTop (nhds (Real.log 2)) :=
    (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hadd
  have hmul : Tendsto (fun x : ℝ => Real.sqrt (x⁻¹ + 1) * Real.log (1 + Real.sqrt (x⁻¹ + 1)))
      atTop (nhds (1 * Real.log 2)) := hsq.mul hlog
  simpa using hmul.sub (tendsto_const_nhds (x := Real.log 2))

theorem OMA.solution : type_of% @OMA.S_mo_272100.main := by
  have hsum : Tendsto
      (fun x : ℝ =>
        (Real.sqrt (x⁻¹ + 1) - 1) * ((1 / 2 : ℝ) * Real.log x) +
        (Real.sqrt (x⁻¹ + 1) * Real.log (1 + Real.sqrt (x⁻¹ + 1)) - Real.log 2))
      atTop (nhds 0) := by
    simpa using tendsto_term1.add tendsto_term2
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  unfold geodesicAux
  rw [arsinh_sqrt_eq hx]
  ring
