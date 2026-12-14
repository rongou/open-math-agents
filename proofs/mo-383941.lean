import OMAStatements.S_mo_383941
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.Opposites

open OMA.S_mo_383941 CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_383941.main := by
  intro C _ F
  rw [← Functor.Elements.hasInitial_iff_isRepresentable F]
  exact ⟨fun _ => inferInstance, fun _ => hasInitial_of_hasTerminal_op⟩
