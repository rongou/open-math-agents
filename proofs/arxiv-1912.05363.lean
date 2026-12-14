import OMAStatements.S_arxiv_1912_05363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05363.main := by
  intro R _ P gamma Gamma hg hG
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-Gamma) * hg
  · linear_combination (-gamma) * hG
  · ring
  · ring
  · ring
  · ring
