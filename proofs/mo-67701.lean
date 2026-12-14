import OMAStatements.S_mo_67701
import Mathlib
open CategoryTheory ContinuousLinearMap OMA.S_mo_67701
theorem OMA.solution : type_of% @OMA.S_mo_67701.main := by
  refine ⟨NatIso.ofComponents (fun H => (adjoint (𝕜 := ℂ) (E := ℂ) (F := H.carrier)).toEquiv.toIso) fun {H K} f => ConcreteCategory.hom_ext _ _ fun p => adjoint_comp (show H.carrier →L[ℂ] K.carrier from f) (show ℂ →L[ℂ] H.carrier from p), adjoint_id (𝕜 := ℂ) (E := ℂ), fun H => ⟨⟨fun p q h => ext_ring h, fun x => ⟨toSpanSingleton ℂ x, by simp⟩⟩, InnerProductSpace.toDual ℂ H.carrier, fun x y => InnerProductSpace.toDual_apply_apply, fun p => ?_⟩⟩
  change adjoint (show ℂ →L[ℂ] H.carrier from p) = _
  ext y
  simpa using adjoint_inner_right (show ℂ →L[ℂ] H.carrier from p) 1 y
