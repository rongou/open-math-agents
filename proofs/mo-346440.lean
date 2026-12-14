import OMAStatements.S_mo_346440
import Mathlib

open OMA.S_mo_346440 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346440.main) := by
  intro h
  apply h 1 le_rfl
  rw [Matrix.det_unique]
  simp [x]
