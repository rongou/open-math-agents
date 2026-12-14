import OMAStatements.S_arxiv_1801_02369

open OMA.S_arxiv_1801_02369

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_02369.main := by
  intro R _ _ _ W u v _ _
  constructor
  · rintro ⟨h, _, _, hh⟩
    refine ⟨h 0 1, h 1 0, ?_⟩
    have he := congrArg (· 0 0) hh
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two] at he
    simpa [differential, mul_comm, add_comm] using he
  · rintro ⟨a, b, h⟩
    refine ⟨!![0, a; b, 0], rfl, rfl, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [differential, mul_comm, add_comm] at h ⊢ <;>
      exact h
