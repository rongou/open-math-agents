import OMAStatements.S_arxiv_2504_09901

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09901.main := by
  let u : ℝ := Real.pi / 6
  refine ⟨![2 * u, u, u, 3 * u, u, u],
    ![u, 2 * u, 2 * u, 2 * u, 2 * u, 2 * u],
    ![3 * u, 3 * u, 3 * u, u, 3 * u, 3 * u],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [u] <;> (repeat' apply And.intro) <;> linarith [Real.pi_pos]
  all_goals
    simp [u]
    ring
