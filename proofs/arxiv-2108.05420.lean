import OMAStatements.S_arxiv_2108_05420
import Mathlib

open OMA.S_arxiv_2108_05420

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_05420.main := by
  intro E k hk
  have hsum : ∑ i ∈ Finset.range k, stepError E i = E k - E 0 := by
    unfold stepError
    exact Finset.sum_range_sub E k
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum]; ring
  · rw [← hsum]; exact Finset.abs_sum_le_sum_abs _ _
  · have h := Finset.sum_le_card_nsmul (Finset.range k)
      (fun i => |stepError E i|)
      (maxStepError E k hk) (by
        intro i hi
        unfold maxStepError
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun j => |stepError E j|) hi))
    rw [Finset.card_range, nsmul_eq_mul] at h
    exact h

