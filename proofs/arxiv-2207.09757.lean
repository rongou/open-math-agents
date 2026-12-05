import OMAStatements.S_arxiv_2207_09757
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2207_09757.main) := by
  intro h
  have h1 := h 0 2 (by norm_num) 1 (by norm_num)
  have e1 : OMA.S_arxiv_2207_09757.L (((0 : ℕ) : ℚ) + 1 / 2) 2 1 = 10 := by
    norm_num [OMA.S_arxiv_2207_09757.L, Finset.prod_range_succ, Nat.choose]
  have e2 : OMA.S_arxiv_2207_09757.L (((0 : ℕ) : ℚ) + 1 / 2) 2 ((2 - 1 + 0) / 2) = 1 := by
    norm_num [OMA.S_arxiv_2207_09757.L]
  rw [e1, e2] at h1
  norm_num at h1
