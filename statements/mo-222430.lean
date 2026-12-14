import Mathlib
/-! # Unramified extension of number fields
https://mathoverflow.net/questions/222430 -/
namespace OMA.S_mo_222430
open NumberField
abbrev C := ↥(algebraicClosure ℚ ℂ)

theorem main : ∃ g : C ≃ₐ[ℚ] C, g ≠ 1 ∧ ∀ (K : IntermediateField ℚ C) [NumberField K] [IsGalois ℚ K], IsUnit (discr K) → ∀ x : K, g (x : C) = x := by sorry
end OMA.S_mo_222430
