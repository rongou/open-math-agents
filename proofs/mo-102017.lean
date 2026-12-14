import OMAStatements.S_mo_102017
import Mathlib

open OMA.S_mo_102017

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_102017.main) := by
  intro h
  let M : Mat 2 := !![0, 1; 1, 0]
  have hn : ∀ i j, 0 ≤ M i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [M]
  have hs : ∀ j, ∑ i, M i j = 1 := by
    intro j
    fin_cases j <;> norm_num [M, Fin.sum_univ_two]
  obtain ⟨_, B, hb, _, _⟩ := h 2 (by decide) M hn hs
  have hz : (1 - R M).det = 0 := by
    norm_num [Matrix.det_fin_two, R, D, M, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
  have he := congrArg Matrix.det hb
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at he
  exact zero_ne_one he
