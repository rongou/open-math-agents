import OMAStatements.S_arxiv_2406_18855
import Mathlib

open OMA.S_arxiv_2406_18855 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_18855.main := by
  intro n c a
  intro ρ
  constructor
  · congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [ρ]
    rw [← Real.exp_sum]
    congr 1
    have h : ∑ i : Fin n, a (grid (σ i)) = ∑ i : Fin n, a (grid i) :=
      Equiv.sum_comp σ (fun i => a (grid i))
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, h]
    ring
  · simp only [partition]
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
