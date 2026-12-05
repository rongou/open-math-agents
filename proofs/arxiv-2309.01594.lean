import OMAStatements.S_arxiv_2309_01594
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_01594.main) := by
  intro h
  have h1 := h (1, 0) (1, 0)
  revert h1
  decide +kernel
