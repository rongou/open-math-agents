import OMAStatements.S_arxiv_2608_28484
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_28484.main := by
  intro ι R _ _ _ E _ w
  unfold Matrix.permanent
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fintype.prod_sum]
