import OMAStatements.S_arxiv_2001_09892
import Mathlib

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_09892.main := by
  intro s r hs0 hs1 hr0 hr1
  have hs' : 0 < 1 - s := by linarith
  have hb : 1 ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
  -- antiderivatives
  have hd1 : ∀ x ∈ Ioo (1 : ℝ) (1 / r),
      HasDerivAt (fun y : ℝ => (y ^ 2 - 1) ^ (1 - s) / (2 * (1 - s)))
        (x * (x ^ 2 - 1) ^ (-s)) x := by
    intro x hx
    have hq : 0 < x ^ 2 - 1 := by nlinarith [hx.1]
    have h0 : HasDerivAt (fun y : ℝ => y ^ 2 - 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).sub_const 1
    have h1 := (h0.rpow_const (p := 1 - s) (Or.inl hq.ne')).div_const (2 * (1 - s))
    refine h1.congr_deriv ?_
    rw [show 1 - s - 1 = -s by ring]
    field_simp
  have hd2 : ∀ x ∈ Ioo (1 : ℝ) (1 / r),
      HasDerivAt (fun y : ℝ => y ^ (2 - 2 * s) / (2 - 2 * s)) (x * x ^ (-2 * s)) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h2 := (Real.hasDerivAt_rpow_const (p := 2 - 2 * s) (Or.inl hx0.ne')).div_const
      (2 - 2 * s)
    refine h2.congr_deriv ?_
    rw [show 2 - 2 * s - 1 = 1 + (-2 * s) by ring, Real.rpow_add hx0, Real.rpow_one]
    have : (2 - 2 * s) ≠ 0 := by linarith
    field_simp
  have hc1 : ContinuousOn (fun y : ℝ => (y ^ 2 - 1) ^ (1 - s) / (2 * (1 - s)))
      (Icc 1 (1 / r)) := by
    apply ContinuousOn.div_const
    exact ContinuousOn.rpow_const (by fun_prop) (fun x _ => Or.inr hs'.le)
  have hc2 : ContinuousOn (fun y : ℝ => y ^ (2 - 2 * s) / (2 - 2 * s)) (Icc 1 (1 / r)) := by
    apply ContinuousOn.div_const
    exact ContinuousOn.rpow_const continuousOn_id
      (fun x hx => Or.inl (by linarith [hx.1] : (0 : ℝ) < x).ne')
  have g1int : IntegrableOn (fun t : ℝ => t * (t ^ 2 - 1) ^ (-s)) (Ioc 1 (1 / r)) := by
    apply intervalIntegral.integrableOn_deriv_of_nonneg hc1 hd1
    intro x hx
    have hq : 0 < x ^ 2 - 1 := by nlinarith [hx.1]
    have : 0 < x := by linarith [hx.1]
    positivity
  have g2int : IntervalIntegrable (fun t : ℝ => t * t ^ (-2 * s)) MeasureTheory.volume 1
      (1 / r) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb]
    apply ContinuousOn.mul continuousOn_id
    exact ContinuousOn.rpow_const continuousOn_id
      (fun x hx => Or.inl (by linarith [hx.1] : (0 : ℝ) < x).ne')
  have hint : IntervalIntegrable (fun t : ℝ => t * ((t ^ 2 - 1) ^ (-s) - t ^ (-2 * s)))
      MeasureTheory.volume 1 (1 / r) := by
    have := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 g1int).sub g2int
    refine this.congr ?_
    intro t _
    simp only [mul_sub]
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb (hc1.sub hc2)
    (fun x hx => ((hd1 x hx).sub (hd2 x hx)).congr_deriv (by ring)) hint
  -- evaluate
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hP0 : 0 < r ^ (2 * (1 - s)) := Real.rpow_pos_of_pos hr0 _
  have e1 : ((1 / r) ^ 2 - 1) ^ (1 - s) = (1 - r ^ 2) ^ (1 - s) / r ^ (2 * (1 - s)) := by
    rw [show (1 / r) ^ 2 - 1 = (1 - r ^ 2) / r ^ 2 by field_simp,
      Real.div_rpow hr2.le (by positivity), ← Real.rpow_two, ← Real.rpow_mul hr0.le]
  have e2 : (1 / r) ^ (2 - 2 * s) = 1 / r ^ (2 * (1 - s)) := by
    rw [Real.div_rpow zero_le_one hr0.le, Real.one_rpow, show 2 - 2 * s = 2 * (1 - s) by ring]
  have e3 : ((1 : ℝ) ^ 2 - 1) ^ (1 - s) = 0 := by
    rw [one_pow, sub_self, Real.zero_rpow hs'.ne']
  have hval : (∫ t in (1 : ℝ)..(1 / r), t * ((t ^ 2 - 1) ^ (-s) - t ^ (-2 * s))) =
      (((1 - r ^ 2) ^ (1 - s) - 1) / r ^ (2 * (1 - s)) + 1) / (2 * (1 - s)) := by
    rw [hF]
    simp only [Pi.sub_apply, e1, e2, e3, Real.one_rpow]
    rw [show (2 : ℝ) - 2 * s = 2 * (1 - s) by ring]
    generalize (1 - r ^ 2) ^ (1 - s) = A
    have : r ^ (2 * (1 - s)) ≠ 0 := hP0.ne'
    field_simp
    ring
  -- bounds
  have hA1 : (1 - r ^ 2) ^ (1 - s) ≤ 1 :=
    Real.rpow_le_one hr2.le (by nlinarith) hs'.le
  have hA2 : 1 - r ^ 2 ≤ (1 - r ^ 2) ^ (1 - s) := by
    have := Real.rpow_le_rpow_of_exponent_ge hr2 (by nlinarith) (by linarith : 1 - s ≤ 1)
    rwa [Real.rpow_one] at this
  have hP : r ^ 2 ≤ r ^ (2 * (1 - s)) := by
    have := Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (by linarith : 2 * (1 - s) ≤ 2)
    rwa [Real.rpow_two] at this
  have h2s : 0 < 2 * (1 - s) := by linarith
  refine ⟨hval, ?_, ?_⟩
  · apply div_nonneg _ h2s.le
    rw [div_add_one hP0.ne']
    apply div_nonneg _ hP0.le
    linarith
  · apply div_le_div_of_nonneg_right _ h2s.le
    have : ((1 - r ^ 2) ^ (1 - s) - 1) / r ^ (2 * (1 - s)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hP0.le
    linarith
