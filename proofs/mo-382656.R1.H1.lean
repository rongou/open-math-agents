import OMAReductions.R_mo_382656_R1
import Mathlib

-- Step mo-382656.R1.H1

namespace OMA.Sol_mo_382656_R1_H1

open OMA.S_mo_382656
open scoped InnerProductSpace

theorem fn_eq (c s : ℝ) : (fun y : Plane => c * ‖y‖ ^ (-s)) = fun y => c * (‖y‖ ^ 2) ^ (-s / 2) := by
  funext y
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg y)]; push_cast; ring_nf

theorem hd1 (c s : ℝ) (y : Plane) (hy : y ≠ 0) : HasFDerivAt (fun y : Plane => c * (‖y‖ ^ 2) ^ (-s / 2))
      ((c * (-s) * (‖y‖ ^ 2) ^ (-s / 2 - 1)) • innerSL ℝ y) y := by
  have hn : HasFDerivAt (fun y : Plane => ‖y‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hp := (hn.rpow_const (p := -s/2) (Or.inl (by positivity))).const_mul c
  refine hp.congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.coe_smul', Pi.smul_apply]; push_cast; ring

theorem hd2 (c s : ℝ) (z w : Plane) (hz : z ≠ 0)
    (h : (s + 2) * ⟪z, w⟫_ℝ ^ 2 = ‖z‖ ^ 2 * ‖w‖ ^ 2) :
    fderiv ℝ (fun y : Plane => (c * (-s) * (‖y‖ ^ 2) ^ (-s / 2 - 1)) • innerSL ℝ y) z w w = 0 := by
  have hpos : 0 < ‖z‖ ^ 2 := by positivity
  have hn : HasFDerivAt (fun y : Plane => ‖y‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hg := ((hn.rpow_const (p := -s/2-1) (Or.inl hpos.ne')).const_mul (c * (-s)))
  have hL : HasFDerivAt (fun y : Plane => innerSL ℝ y) (innerSL ℝ) z := (innerSL ℝ).hasFDerivAt
  have := hg.smul hL
  rw [show (fun y : Plane => (c * (-s) * (‖y‖ ^ 2) ^ (-s / 2 - 1)) • innerSL ℝ y)
    = (fun y : Plane => (c * (-s) * (‖y‖ ^ 2) ^ (-s / 2 - 1))) • (fun y => innerSL ℝ y) from rfl, this.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  have e2 : (‖z‖ ^ 2) ^ (-s / 2 - 1) = (‖z‖ ^ 2) ^ (-s / 2 - 1 - 1) * ‖z‖^2 := by
    conv_lhs => rw [show (-s / 2 - 1) = (-s / 2 - 1 - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
  rw [show (innerSL ℝ w) w = ‖w‖^2 from real_inner_self_eq_norm_sq w, e2]; push_cast
  linear_combination (c * s * (‖z‖ ^ 2) ^ (-s / 2 - 1 - 1)) * h

theorem h1_proof : OMA.R_mo_382656_R1.H1 := by
  unfold OMA.R_mo_382656_R1.H1
  intro s _ _ v hv x y
  unfold kernel
  split_ifs with hxy
  · rfl
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hxy
  set z := x - y
  set w := v x - v y
  have h := hv x y hxy
  have hR : rieszPotential s = fun y : Plane => rieszConstant s * (‖y‖ ^ 2) ^ (-s / 2) := by
    unfold rieszPotential; exact fn_eq _ _
  rw [hR, iteratedFDeriv_two_apply]
  have hev : fderiv ℝ (fun y : Plane => rieszConstant s * (‖y‖ ^ 2) ^ (-s / 2)) =ᶠ[nhds z]
      fun y => (rieszConstant s * (-s) * (‖y‖ ^ 2) ^ (-s / 2 - 1)) • innerSL ℝ y := by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy using (hd1 _ s y hy).fderiv
  rw [hev.fderiv_eq]
  exact hd2 _ s z w hz h

end OMA.Sol_mo_382656_R1_H1

theorem OMA.solution : OMA.R_mo_382656_R1.H1 := OMA.Sol_mo_382656_R1_H1.h1_proof
