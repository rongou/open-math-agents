import OMAStatements.S_arxiv_2302_10378

-- Lemma 3.3 matrices of arXiv:2302.10378. Everything is a finite computation: the determinants are
-- expanded and checked by ring, and they vanish only at z = 0 because they are sums of even powers.
-- Symmetry and entry shape are checked entrywise by rfl; nonvanishing picks a nonzero coordinate
-- and closes by positivity.

open OMA.S_arxiv_2302_10378

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10378.main := by
  have d2 (z : Fin 2 → ℝ) : (M24 z).det = -(z 0 ^ 2 + z 1 ^ 2) := by
    simp [M24]; ring
  have d4 (z : Fin 3 → ℝ) : (M37 z).det = (z 0 ^ 2 + z 1 ^ 2) ^ 2 + 4 * z 2 ^ 4 := by
    simp [M37, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; ring
  refine ⟨fun z => ⟨.ext fun i j => ?_, fun i j => ?_, d2 z, fun hz => ?_⟩,
    fun z => ⟨.ext fun i j => ?_, fun i j => ?_, d4 z, fun hz => ?_⟩, fun s x => ?_⟩
  any_goals (fin_cases i <;> fin_cases j <;>
    first | rfl | exact .inr ⟨_, .inl rfl⟩ | exact .inr ⟨_, .inr rfl⟩)
  any_goals (obtain ⟨i, hi⟩ := Function.ne_iff.1 hz; fin_cases i <;> simp at hi <;>
    simp only [d2, d4, neg_ne_zero] <;> positivity)
  simp [g, M37, dotProduct, Fin.sum_univ_succ]; ring
