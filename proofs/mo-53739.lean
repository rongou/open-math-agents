import OMAStatements.S_mo_53739
import Mathlib

open OMA.S_mo_53739


theorem OMA.solution : type_of% @OMA.S_mo_53739.main := by
  intro c hc
  refine ⟨fun x hx => ?_, by norm_num, by norm_num, by norm_num⟩
  have hx0 : x + c ≠ 0 := ne_of_gt (by linarith)
  have h0 := (hasDerivAt_id' x).add_const c
  refine ⟨(h0.inv hx0).congr_deriv (by ring), ?_⟩
  have h3 := ((h0.pow 2).inv (pow_ne_zero 2 hx0)).neg
  exact h3.congr_deriv (by norm_num <;> field_simp <;> ring)
