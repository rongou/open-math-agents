import OMAStatements.S_mo_289993
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  refine ⟨2/(3*(ε/2)), ε/2, by linarith, by linarith, ?_, ?_, ?_⟩
  · exact ((hasDerivAt_pow 2 (0:ℝ)).sub ((hasDerivAt_pow 3 (0:ℝ)).const_mul _)).congr_deriv (by simp)
  · exact ((hasDerivAt_pow 2 (ε/2)).sub ((hasDerivAt_pow 3 (ε/2)).const_mul _)).congr_deriv (by norm_num; field_simp; ring)
  · exact (((hasDerivAt_id (0:ℝ)).const_mul 2).sub ((hasDerivAt_pow 2 (0:ℝ)).const_mul _)).congr_deriv (by simp)
