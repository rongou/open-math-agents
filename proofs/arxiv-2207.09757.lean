import OMAStatements.S_arxiv_2207_09757
import Mathlib

open OMA.S_arxiv_2207_09757

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2207_09757.main) := by
  intro h
  have hcex := h 0 3 (by decide) 2 (by decide)
  norm_num [L, Finset.prod_range_succ, Nat.choose] at hcex
