import OMAStatements.S_mo_407813
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_407813.main := by
  intro x
  have ht : ∀ y, HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y := by
    intro y
    have e : Real.tanh = fun y => Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
    have hc := (Real.cosh_pos y).ne'
    rw [e]
    exact ((Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) hc).congr_deriv (by field_simp <;> ring)
  refine ⟨ht x, ?_⟩
  exact (((ht x).pow 2).const_sub 1).congr_deriv (by simp <;> ring)
