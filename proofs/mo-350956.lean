import OMAStatements.S_mo_350956
import Mathlib

open OMA.S_mo_350956

theorem OMA.solution : type_of% @OMA.S_mo_350956.main := by
  intro d h p
  have hp := h p
  simp [abutment] at hp
  have hi := LinearMap.ker_eq_bot.mp hp.1
  have hr : rowZero (p+2) = p+1 := by simp [rowZero]
  have he : Module.finrank F (V (rowZero (p+2))) = Module.finrank F (V (p+1)) := by rw [hr]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩
