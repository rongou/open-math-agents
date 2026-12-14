import OMAStatements.S_mo_89325
import Mathlib

open OMA.S_mo_89325 in
theorem OMA.solution : type_of% @OMA.S_mo_89325.main := by
  intro b hI
  have hn : ∀ x : ℝ, ‖integrand 0 b x‖ = |x|⁻¹ * Real.exp (-x^2/2) := by
    intro x
    simp only [integrand, norm_mul, Complex.norm_exp]
    norm_num [Real.sqrt_sq_eq_abs]
    left
    simp [pow_two, Complex.mul_re]
  have h1 : MeasureTheory.IntegrableOn (fun x => ‖integrand 0 b x‖) (Set.Ioc 0 1) :=
    hI.norm.integrableOn
  have h2 : MeasureTheory.IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc 0 1) := by
    refine (h1.const_mul (Real.exp (1/2))).mono' (measurable_inv.aestronglyMeasurable) ?_
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_
    rw [hn, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hx.1), abs_of_pos hx.1]
    have : Real.exp (1/2) * Real.exp (-x^2/2) ≥ 1 := by
      rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith [hx.2, hx.1]
    have hp : 0 < x⁻¹ := inv_pos.2 hx.1
    nlinarith
  have : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h2
  rw [intervalIntegrable_inv_iff] at this
  norm_num [Set.uIcc_of_le] at this
