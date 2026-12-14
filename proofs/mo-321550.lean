import OMAStatements.S_mo_321550
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321550.main := by
  rintro f hf ⟨C, hC⟩ z w
  exact hf.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩) z w
