import OMAStatements.S_mo_304145
import Mathlib

open OMA.S_mo_304145


theorem OMA.solution : type_of% @OMA.S_mo_304145.main := by
  intro s hs hs1
  have h0 : ∀ c x, fracConst c s x = 0 := by
    intro c x; unfold fracConst; rw [show 2*c - c - c = 0 by ring]; simp
  simp only [h0, zero_mul]
  refine ⟨?_, ?_, by simp, by simp, trivial⟩
  · rw [MeasureTheory.memLp_const_iff (by norm_num) (by norm_num)]; simp
  · rw [MeasureTheory.memLp_const_iff (by norm_num) (by norm_num)]; simp
