import OMAStatements.S_mo_307189

-- Problem: Nevanlinna functions of exp (MathOverflow 307189)
-- Credit: @yhay81
-- exp is entire, so it has no poles; log⁺ |exp (r e^{iθ})| = max 0 (r cos θ), whose average
-- over [0, 2π] is r/π (split at π/2 and 3π/2).

open Real

namespace OMA.P307189

lemma lc : ValueDistribution.logCounting Complex.exp ⊤ = 0 := by
  have h := ValueDistribution.logCounting_add_analyticOn (f := (0 : ℂ → ℂ)) (g := Complex.exp)
    (fun x => (analyticAt_const (v := (0 : ℂ))).meromorphicAt) (Complex.analyticOnNhd_univ_iff_differentiable.2 Complex.differentiable_exp
      |>.analyticOn)
  simpa using h

lemma integrand (r θ : ℝ) :
    log⁺ ‖Complex.exp (circleMap 0 r θ)‖ = max 0 (r * Real.cos θ) := by
  rw [Complex.norm_exp, Real.posLog_def]
  simp [circleMap, Complex.exp_re, Real.log_exp]

lemma cont (r : ℝ) : Continuous (fun θ : ℝ => max 0 (r * Real.cos θ)) := by fun_prop

lemma integral_max (r : ℝ) (hr : 0 < r) :
    ∫ θ in (0 : ℝ)..2 * π, max 0 (r * Real.cos θ) = 2 * r := by
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ => max 0 (r * Real.cos θ))
      MeasureTheory.volume a b := fun a b => (cont r).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 (π / 2)) (hii (π / 2) (2 * π)),
    ← intervalIntegral.integral_add_adjacent_intervals (hii (π / 2) (3 * π / 2))
      (hii (3 * π / 2) (2 * π))]
  have hpi := Real.pi_pos
  have e1 : ∫ θ in (0 : ℝ)..π / 2, max 0 (r * Real.cos θ) = ∫ θ in (0 : ℝ)..π / 2, r * Real.cos θ := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith)] at hθ
    exact max_eq_right (mul_nonneg hr.le
      (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hθ.1]) hθ.2))
  have e2 : ∫ θ in (π / 2)..3 * π / 2, max 0 (r * Real.cos θ) = ∫ θ in (π / 2)..3 * π / 2, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith)] at hθ
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hr.le
      (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2])))
  have e3 : ∫ θ in (3 * π / 2)..2 * π, max 0 (r * Real.cos θ) =
      ∫ θ in (3 * π / 2)..2 * π, r * Real.cos θ := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith)] at hθ
    have : Real.cos θ = Real.cos (θ - 2 * π) := by rw [Real.cos_sub_two_pi]
    refine max_eq_right (mul_nonneg hr.le ?_)
    rw [this]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [e1, e2, e3, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_cos, intervalIntegral.integral_zero]
  have s3 : Real.sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [s3, Real.sin_pi_div_two, Real.sin_zero, Real.sin_two_pi]
  ring

theorem sol : ∀ r : ℝ, 0 < r →
    ValueDistribution.logCounting Complex.exp ⊤ r = 0 ∧
      ValueDistribution.characteristic Complex.exp ⊤ r = r / Real.pi := by
  intro r hr
  refine ⟨by rw [lc]; rfl, ?_⟩
  rw [ValueDistribution.characteristic, Pi.add_apply, lc, Pi.zero_apply, add_zero,
    ValueDistribution.proximity_top, circleAverage_def]
  simp_rw [integrand]
  rw [integral_max r hr, smul_eq_mul]
  field_simp

end OMA.P307189

theorem OMA.solution : type_of% @OMA.S_mo_307189.main := OMA.P307189.sol
