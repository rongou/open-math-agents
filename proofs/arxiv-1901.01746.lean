import OMAStatements.S_arxiv_1901_01746
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_01746.main := by
  intro F _ V _ _ q x y h
  apply eq_neg_of_add_eq_zero_left
  rw [CliffordAlgebra.ι_mul_ι_add_swap, h, map_zero]
