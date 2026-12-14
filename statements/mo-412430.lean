import Mathlib

/-!
# Stinespring's theorem: can we choose the dilation to be an isometry?

Source: https://mathoverflow.net/questions/412430
Credit: @marcusbuffett

Apply unital Stinespring to the unitization extension as in the question.
The unit identity forces the implementing map to be isometric. Restricting
the representation to the original algebra preserves the compression.
-/

namespace OMA.S_mo_412430

open ContinuousLinearMap

theorem main :
    ∀ (A H K : Type) [NonUnitalCStarAlgebra A]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (φ : A →L[ℂ] (H →L[ℂ] H))
      (κ : Unitization ℂ A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K),
      (∀ (a : A) (z : ℂ),
        V.adjoint ∘L κ (Unitization.inl z + Unitization.inr a) ∘L V =
          φ a + z • (1 : H →L[ℂ] H)) →
      ∃ π : A →⋆ₙₐ[ℂ] (K →L[ℂ] K),
        Isometry V ∧ ∀ a, V.adjoint ∘L π a ∘L V = φ a := by
  sorry

end OMA.S_mo_412430
