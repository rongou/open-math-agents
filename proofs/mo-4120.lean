import OMAStatements.S_mo_4120
import Mathlib
-- Credit: @pankajarm

open AlgebraicGeometry CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_4120.main := by
  intro A B C _ _ _ S _ _ f hf
  refine ⟨Scheme.Spec.map (CommRingCat.ofHom (IsLocalization.lift (M := S) (S := B) hf)).op, ?_⟩
  rw [← Functor.map_comp, ← op_comp]
  congr 2
  ext x
  simp
