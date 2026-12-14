import OMAStatements.S_arxiv_2405_04331

open OMA.S_arxiv_2405_04331

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_04331.main := by
  intro Y htr
  have htr' : Y 0 0 + Y 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J, rotTwo, rotFour, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.trace, Fin.sum_univ_two] <;>
    ring_nf <;>
    rw [hsq] <;>
    linarith
