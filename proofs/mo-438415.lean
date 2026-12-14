import OMAStatements.S_mo_438415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_438415.main := by
  intro a b C hb hC x hx
  have hu' : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (a + y) / (2 * b)) (1 / (2 * b)) y := fun y => by
    simpa using ((hasDerivAt_id y).const_add a).div_const (2 * b)
  have htan : ∀ y : ℝ, Real.cos ((a + y) / (2 * b)) ≠ 0 →
      HasDerivAt (fun y : ℝ => Real.tan ((a + y) / (2 * b)))
        (1 / Real.cos ((a + y) / (2 * b)) ^ 2 * (1 / (2 * b))) y :=
    fun y hy => by
      have := (Real.hasDerivAt_tan hy).comp y (hu' y)
      exact this
  have hd1 : ∀ y : ℝ, Real.cos ((a + y) / (2 * b)) ≠ 0 →
      HasDerivAt (OMA.S_mo_438415.h a b C) (Real.tan ((a + y) / (2 * b)) / b) y := by
    intro y hy
    have h1 := ((htan y hy).pow 2).const_add 1
    have hpos : 0 < 1 + Real.tan ((a + y) / (2 * b)) ^ 2 := by positivity
    have h2 := (h1.log hpos.ne').sub_const (Real.log (2 * C * b ^ 2))
    refine h2.congr_deriv ?_
    have hs := Real.sin_sq_add_cos_sq ((a + y) / (2 * b))
    simp only [Pi.pow_apply]
    norm_num
    rw [Real.tan_eq_sin_div_cos]
    field_simp
    linear_combination (-Real.sin ((a + y) / (2 * b))) * hs
  have hcont : Continuous (fun y : ℝ => Real.cos ((a + y) / (2 * b))) := by fun_prop
  have hopen : ∀ᶠ y in nhds x, Real.cos ((a + y) / (2 * b)) ≠ 0 :=
    hcont.continuousAt.eventually_ne hx
  have heq : deriv (OMA.S_mo_438415.h a b C) =ᶠ[nhds x]
      fun y => Real.tan ((a + y) / (2 * b)) / b :=
    hopen.mono fun y hy => (hd1 y hy).deriv
  rw [heq.deriv_eq, ((htan x hx).div_const b).deriv]
  have hb2 : 0 < 2 * C * b ^ 2 := by positivity
  have hpos : 0 < 1 + Real.tan ((a + x) / (2 * b)) ^ 2 := by positivity
  simp only [OMA.S_mo_438415.h]
  rw [Real.exp_sub, Real.exp_log hpos, Real.exp_log hb2, Real.tan_eq_sin_div_cos]
  have hs := Real.sin_sq_add_cos_sq ((a + x) / (2 * b))
  field_simp
  linear_combination -hs
