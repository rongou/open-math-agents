import OMAStatements.S_mo_351608
import Mathlib
open OMA.S_mo_351608
theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrFun (congrFun h 0) 0
    simp [X, Y, Matrix.mul_fin_two] at this
    exact Complex.I_ne_zero (by linear_combination this / 2)
  · have := congrFun (congrFun h 0) 1
    simp [X, Z, Matrix.mul_fin_two] at this
    norm_num at this
  · have := congrFun (congrFun h 0) 1
    simp [Y, Z, Matrix.mul_fin_two] at this
    exact Complex.I_ne_zero (by linear_combination this / 2)
