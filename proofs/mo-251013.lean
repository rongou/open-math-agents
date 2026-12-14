import OMAStatements.S_mo_251013
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251013.main := by
  intro s h1 h2
  have hl : Real.log (s - 1) < 0 := Real.log_neg (by linarith) (by linarith)
  have hz : 0 < (riemannZeta (s : ℂ)).re := riemannZeta_re_pos_of_one_lt h1
  exact mul_neg_of_neg_of_pos hl hz
