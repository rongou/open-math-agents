import OMAStatements.S_mo_316655
import Mathlib

open AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_316655.main := by
  intro X Y f hf
  rw [← AlgebraicGeometry.IsImmersion.isImmersion_iff_exists]
  exact ⟨fun h => h.isLocallyClosed_range, fun h => { __ := hf, isLocallyClosed_range := h }⟩
