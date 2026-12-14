import OMAStatements.S_mo_251723
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251723.main := by
  intro K _ _ M hM hd
  have e := congrFun (congrFun hM 0) 0
  have e2 := congrFun (congrFun hM 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e e2
  rw [Matrix.det_fin_two] at hd
  have ht : M 0 0 + M 1 1 = 0 := by
    have h1 : (M 0 0 + M 1 1) ^ 2 = 0 := by linear_combination e + e2 + 2 * hd
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, ht, Matrix.det_fin_two, hd]
    simp [sub_eq_add_neg]
  · rw [Matrix.det_fin_two]
    simp [Matrix.sub_apply]
    linear_combination hd - ht
  · rw [Matrix.det_fin_two]
    simp [Matrix.add_apply]
    linear_combination hd + ht
