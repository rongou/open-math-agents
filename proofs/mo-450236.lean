import OMAStatements.S_mo_450236
import Mathlib
open OMA.S_mo_450236 in
theorem OMA.solution : type_of% @OMA.S_mo_450236.main := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hd : ∀ i j : Fin 4, dot i j = (∑ k, vertices i k * vertices j k) / 3 := by
    intro i j
    simp only [dot, unitVertex, div_mul_div_comm, h3, Finset.sum_div]
  have hpos : 0 < Real.arccos (-1/3) := Real.arccos_pos.2 (by norm_num)
  refine ⟨fun i => ?_, by unfold radius; positivity, fun i j hij => ?_⟩
  · rw [hd]; fin_cases i <;> simp [vertices, Fin.sum_univ_three] <;> norm_num
  · have e : dot i j = -1/3 := by
      rw [hd]; fin_cases i <;> fin_cases j <;> simp [vertices, Fin.sum_univ_three] at hij ⊢ <;> norm_num
    refine ⟨e, ?_⟩
    rw [e, radius, one_div, inv_mul_cancel₀ hpos.ne']
