import OMAStatements.S_mo_204369
import Mathlib
open OMA.S_mo_204369
theorem OMA.solution : type_of% @OMA.S_mo_204369.main := by
  have hG : ∀ s, gaussianLaplace s = Real.sqrt Real.pi * Real.exp (s^2 / 4) := by
    intro s
    unfold gaussianLaplace
    have e : ∀ t, Real.exp (-t^2 - s*t) = Real.exp (s^2/4) * Real.exp (-(1:ℝ) * (t + s/2)^2) := by
      intro t; rw [← Real.exp_add]; congr 1; ring
    simp_rw [e]
    rw [MeasureTheory.integral_const_mul]
    have := MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume) (fun t : ℝ => Real.exp (-(1:ℝ) * t^2)) (s/2)
    rw [this, integral_gaussian]
    simp
    ring
  have hL : (fun x => Real.log (gaussianLaplace x)) = fun x => Real.log (Real.sqrt Real.pi) + x^2/4 := by
    funext x; rw [hG, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have d1 : deriv (fun x : ℝ => Real.log (Real.sqrt Real.pi) + x^2/4) = fun x => x/2 := funext fun x =>
    ((((hasDerivAt_pow 2 x).div_const 4).const_add _).deriv).trans (by norm_num <;> ring)
  have d2 : deriv (fun x : ℝ => x/2) = fun _ => 1/2 := funext fun x =>
    (((hasDerivAt_id x).div_const 2).deriv).trans (by simp)
  have d3 : deriv (fun _ : ℝ => (1:ℝ)/2) = fun _ => 0 := deriv_const' _
  refine ⟨hG, fun s => by rw [hL, d1, d2, d3], fun n => ?_⟩
  rw [hL, d1, d2, d3]
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, deriv_const']; exact ih
