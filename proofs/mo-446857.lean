import OMAStatements.S_mo_446857
import Mathlib
open OMA.S_mo_446857 Real
theorem OMA.solution : type_of% @OMA.S_mo_446857.main := by
  have sm : ContDiff ℝ ⊤ (Function.uncurry fun s t : ℝ => (![s*cos t,s*sin t,t] : V)) := by
    apply contDiff_pi.mpr; intro i; fin_cases i <;> simp [Function.uncurry] <;> fun_prop
  refine ⟨fun s t => ![s*cos t,s*sin t,t], fun _ t => ![cos t,sin t,0], fun s t => ![-s*sin t,s*cos t,1], fun _ _ => 0, fun _ t => ![-sin t,cos t,0], fun s t => ![-s*cos t,-s*sin t,0], ⟨sm, ?_, fun s t => ⟨?_, ?_, hasDerivAt_const .., ?_, ?_, ?_, fun n hn _ => ?_⟩⟩, ![1,0,0,0], 0, 0, 0, π/2, by simp [lift], fun h => ?_, by simp [dot4, lift], by simp [dot4, lift], Submodule.subset_span (by simp [lift]), by simp [dot4, lift], by simp [dot4, lift]⟩
  any_goals apply hasDerivAt_pi.mpr; intro i; fin_cases i <;> simp <;> first | apply hasDerivAt_const | apply hasDerivAt_id | apply hasDerivAt_sin | apply hasDerivAt_cos | simpa using (hasDerivAt_id s).mul_const (cos t) | simpa using (hasDerivAt_id s).mul_const (sin t) | simpa using (hasDerivAt_cos t).const_mul s | simpa using (hasDerivAt_sin t).const_mul s | simpa using (hasDerivAt_sin t).const_mul (-s)
  · exact Function.LeftInverse.isEmbedding (f := fun p : V => (p 0 * cos (p 2) + p 1 * sin (p 2), p 2)) (fun ⟨s, t⟩ => by simp [Function.uncurry]; linear_combination s * sin_sq_add_cos_sq t) (by fun_prop) sm.continuous
  · simp [dot]
    linear_combination -((s*sin t)^2+(s*cos t)^2+1) * sin_sq_add_cos_sq t + sq_nonneg (s*sin t) + sq_nonneg (s*cos t) + (zero_lt_one : (0:ℝ)<1)
  · simp [dot] at hn ⊢
    linear_combination -(s*(cos t^2 + sin t^2))*hn
  · have := congrArg (fun p : A => p 2) h
    simp [lift] at this
    linarith [pi_pos]
