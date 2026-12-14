import OMAStatements.S_mo_89047
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_89047.main := by
  intro Ω _ μ _ X Y hX hY hXY
  set a := ∫ z, X z ∂μ
  set b := ∫ z, Y z ∂μ
  have e : (fun ω => (X ω - a) * (Y ω - b)) =
      fun ω => X ω * Y ω - b * X ω - a * Y ω + a * b := by
    funext ω; ring
  rw [e, integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_const]
  · simp; ring
  · exact hXY
  · exact hX.const_mul b
  · exact hXY.sub (hX.const_mul b)
  · exact hY.const_mul a
  · exact (hXY.sub (hX.const_mul b)).sub (hY.const_mul a)
  · exact integrable_const _
