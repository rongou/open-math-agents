import OMAStatements.S_mo_407341
open Matrix

open OMA.S_mo_407341

theorem OMA.solution : type_of% @OMA.S_mo_407341.main := by
  intro a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [S, det_fin_two]
  · simp [T, det_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [T, mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S, T, mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
      simp [Complex.I_sq]
