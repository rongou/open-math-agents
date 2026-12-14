import OMAStatements.S_mo_253112
import Mathlib

open OMA.S_mo_253112


theorem OMA.solution : type_of% @OMA.S_mo_253112.main := by
  intro a b c d
  constructor
  · intro s t hs ht
    simp only [energy]
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      nlinarith [le_abs_self (b + c), neg_abs_le (b + c)]
  · rcases le_total 0 (b + c) with h | h
    · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
      simp only [energy]; rw [abs_of_nonneg h]; ring
    · refine ⟨1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
      simp only [energy]; rw [abs_of_nonpos h]; ring
