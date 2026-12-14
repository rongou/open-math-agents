import OMAStatements.S_mo_117674

private lemma elkiesOp_eq_integral_sub (f : ℝ → ℝ) (hf : Continuous f) (y : ℝ)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    OMA.S_mo_117674.elkiesOp f y = ∫ x in (0 : ℝ)..(1 - y), f x := by
  unfold OMA.S_mo_117674.elkiesOp
  have h1 : IntervalIntegrable (fun x => OMA.S_mo_117674.elkiesKernel x y * f x)
      MeasureTheory.volume 0 (1 - y) := by
    have hcont : ContinuousOn f (Set.uIcc 0 (1 - y)) := hf.continuousOn
    refine (hcont.intervalIntegrable).congr ?_
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    simp [OMA.S_mo_117674.elkiesKernel, show x + y ≤ 1 by linarith [hx.2]]
  have h2 : IntervalIntegrable (fun x => OMA.S_mo_117674.elkiesKernel x y * f x)
      MeasureTheory.volume (1 - y) 1 := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    simp [OMA.S_mo_117674.elkiesKernel, show ¬ (x + y ≤ 1) by linarith [hx.1]]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hI1 : ∫ x in (0 : ℝ)..(1 - y), OMA.S_mo_117674.elkiesKernel x y * f x =
      ∫ x in (0 : ℝ)..(1 - y), f x := by
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    simp [OMA.S_mo_117674.elkiesKernel, show x + y ≤ 1 by linarith [hx.2]]
  have hI2 : ∫ x in (1 - y)..(1 : ℝ), OMA.S_mo_117674.elkiesKernel x y * f x = 0 := by
    rw [← intervalIntegral.integral_zero (a := 1 - y) (b := 1) (μ := MeasureTheory.volume)]
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall ?_
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    simp [OMA.S_mo_117674.elkiesKernel, show ¬ (x + y ≤ 1) by linarith [hx.1]]
  rw [hI1, hI2, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_117674.main := by
  intro k y hy0 hy1
  set ω : ℝ := Real.pi * (4 * (k : ℝ) + 1) / 2 with hω_def
  have h4k1 : (4 * (k : ℝ) + 1) ≠ 0 := by
    intro h
    have h4k : (4 * k + 1 : ℤ) = 0 := by exact_mod_cast h
    omega
  have hω_ne : ω ≠ 0 := by
    rw [hω_def]
    exact div_ne_zero (mul_ne_zero Real.pi_ne_zero h4k1) two_ne_zero
  have hf_cont : Continuous (OMA.S_mo_117674.elkiesEigenfunc k) := by
    unfold OMA.S_mo_117674.elkiesEigenfunc
    exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [elkiesOp_eq_integral_sub _ hf_cont y hy0 hy1]
  unfold OMA.S_mo_117674.elkiesEigenfunc OMA.S_mo_117674.elkiesEigenval
  have hint : ∫ x in (0 : ℝ)..(1 - y), Real.cos (ω * x) = Real.sin (ω * (1 - y)) / ω := by
    have h := intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hω_ne
      (a := (0 : ℝ)) (b := 1 - y)
    rw [h, integral_cos]
    simp [div_eq_inv_mul]
  rw [show ∫ x in (0 : ℝ)..(1 - y), Real.cos (Real.pi * (4 * (k : ℝ) + 1) / 2 * x) =
      ∫ x in (0 : ℝ)..(1 - y), Real.cos (ω * x) from rfl, hint]
  have hsin : Real.sin (ω * (1 - y)) = Real.cos (ω * y) := by
    have harg : ω * (1 - y) = (Real.pi / 2 - ω * y) + (k : ℤ) * (2 * Real.pi) := by
      rw [hω_def]
      ring
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two_sub]
  rw [hsin, hω_def]
  field_simp
