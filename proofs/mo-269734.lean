import OMAStatements.S_mo_269734
import Mathlib
open Filter OMA.S_mo_269734
theorem OMA.solution : type_of% @OMA.S_mo_269734.main := by
  have hs (u : Plane) : radius u ^ 2 = u.1^2 + u.2^2 := Real.sq_sqrt (by positivity)
  have z (u : Plane) : radius u = 0 ↔ u = 0 := by simp [radius, Prod.ext_iff, Real.sqrt_eq_zero']; constructor <;> intro h <;> [constructor <;> nlinarith; simp [h]]
  have g (a b c : Plane → ℝ) r : upper a b c r - lower a b c r = radius (splitting a b c r) := by unfold upper lower; ring
  refine fun a b c => ⟨fun r => ?_, fun p D hz hd v hv => ⟨(Real.sqrt_nonneg _).lt_of_ne (Ne.symm ((z _).not.2 (by simpa using hv))), ?_⟩⟩
  · have := hs (splitting a b c r)
    simp only [splitting] at this
    refine ⟨fun E => ?_, by rw [g, hs]; simp [splitting]; ring, by rw [← sub_eq_zero, g, z]; simp [splitting, Prod.ext_iff, sub_eq_zero]⟩
    simp [Matrix.charpoly_fin_two, Matrix.trace, Matrix.det_fin_two, upper, lower, splitting]
    rw [← sub_eq_zero (a := E), ← sub_eq_zero (a := E), ← mul_eq_zero]
    constructor <;> intro h <;> nlinarith
  · have h := hasDerivAt_iff_tendsto_slope_zero.mp ((by simpa using hd : HasFDerivAt _ _ (p + (0:ℝ) • v)).comp_hasDerivAt 0 (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p))
    simp only [Function.comp_apply, id, zero_add, zero_smul, add_zero, one_smul, hz, sub_zero, ContinuousLinearEquiv.coe_coe] at h
    refine ((by unfold radius; fun_prop : Continuous radius).continuousAt.tendsto.comp h).congr' (.of_forall fun t => ?_)
    simp only [Function.comp, g]
    change Real.sqrt ((t⁻¹ * _)^2 + (t⁻¹ * _)^2) = Real.sqrt (_^2 + _^2) / |t|
    rw [← Real.sqrt_sq_eq_abs t, ← Real.sqrt_div (by positivity)]
    simp [div_eq_mul_inv, mul_pow]; ring_nf
