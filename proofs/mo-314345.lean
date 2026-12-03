import OMAStatements.S_mo_314345
import Mathlib
open OMA.S_mo_314345
theorem OMA.solution : type_of% @OMA.S_mo_314345.main := by
  intro B
  refine ⟨1, |B|+1, zero_lt_one, by positivity, ?_, ?_⟩
  · intro u v
    simp [curvature, dot, Fin.sum_univ_four]
  · simp [curvature, dot, shear, Fin.sum_univ_four]
    linarith [neg_abs_le B]
