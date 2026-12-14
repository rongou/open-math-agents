import OMAStatements.S_mo_342379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342379.main := by
  intro ε a b c d h0 h1 h2 h3 h4 h5
  rw [abs_le] at h2 h3 h4 h5
  nlinarith [mul_le_mul_of_nonneg_left h3.2 h0, h3.1, h4.1, h4.2]
