import OMAReductions.R_OeisA87207_conjecture_R1_H2_R1_H1_R1
import Mathlib

open OeisA87207

theorem s33 : a 33 = 18 := by decide +kernel
theorem s18 : a 18 = 3 := by decide +kernel
theorem s3 : a 3 = 2 := by decide +kernel
theorem s2 : a 2 = 1 := by decide +kernel
theorem s1 : a 1 = 0 := by decide +kernel
theorem s66 : a 66 = 19 := by decide +kernel
theorem s19 : a 19 = 128 := by decide +kernel
theorem s128 : a 128 = 1 := by decide +kernel

theorem OMA.solution : OMA.R_OeisA87207_conjecture_R1_H2_R1_H1_R1.H1 := by
  show (∃ k : ℕ, (a^[k]) 33 = 0) ∧ (∃ k : ℕ, (a^[k]) 66 = 0)
  refine ⟨⟨5, ?_⟩, ⟨4, ?_⟩⟩
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, s33, s18, s3, s2, s1]
  · simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, s66, s19, s128, s1]
