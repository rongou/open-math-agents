import OMAStatements.S_arxiv_1809_01262
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_01262.main := by

  intro P _ _ _ _ height K A h ν
  have h2 := DFunLike.congr_fun h ν
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.smul_apply,
    OMA.S_arxiv_1809_01262.layer, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  rw [h2, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro μ _
  by_cases hνμ : ν ≤ μ
  · simp [hνμ, mul_comm]
  · simp [hνμ]
