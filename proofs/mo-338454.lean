import OMAStatements.S_mo_338454
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_338454.main := by
  intro s hs
  have ha : (-s).re < 0 := by simp; linarith
  have hb : (-(s + 1)).re < 0 := by simp; linarith
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have e : (fun t : ℝ => Complex.exp (-s * t) * (1 - Complex.exp (-t))) =
      fun t : ℝ => Complex.exp (-s * t) - Complex.exp (-(s + 1) * t) := by
    funext t
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    ring
  rw [e, integral_sub (integrableOn_exp_mul_complex_Ioi ha 0)
    (integrableOn_exp_mul_complex_Ioi hb 0), integral_exp_mul_complex_Ioi ha 0,
    integral_exp_mul_complex_Ioi hb 0]
  field_simp
  simp
