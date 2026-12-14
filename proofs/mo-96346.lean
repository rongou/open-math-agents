import OMAStatements.S_mo_96346
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_96346.main := by
  intro C D _ _ r l _ _ adj G _
  haveI : r.IsRightAdjoint := adj.isRightAdjoint
  haveI : PreservesLimits r := adj.rightAdjoint_preservesLimits
  refine ⟨fun h => ?_, fun hl => ?_⟩
  · let α : r ⋙ G ⟶ ((r ⋙ G) ⋙ l) ⋙ r := Functor.whiskerLeft (r ⋙ G) adj.unit
    haveI : IsIso α := by
      have : ∀ X, IsIso (α.app X) := fun X => h X
      exact NatIso.isIso_of_isIso_app α
    haveI : PreservesFiniteLimits (((r ⋙ G) ⋙ l) ⋙ r) := preservesFiniteLimits_of_natIso (asIso α)
    exact preservesFiniteLimits_of_reflects_of_preserves ((r ⋙ G) ⋙ l) r
  · haveI := hl
    infer_instance
