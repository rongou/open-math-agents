import Mathlib
/-! # Compatibility of the canonical maps from Kähler differentials
https://mathoverflow.net/questions/237879

Under the identifications in the question, this states that the geometric map
and the canonical map to the double dual agree after identifying one-forms
with the dual of vector fields. -/
namespace OMA.S_mo_237879
open KaehlerDifferential
 theorem main : ∀ (A V F : Type*) [CommRing A] [Algebra ℝ A]
    [AddCommGroup V] [Module A V] [AddCommGroup F] [Module A F]
    (act : V ≃ₗ[A] Derivation ℝ A A)
    (pair : F ≃ₗ[A] Module.Dual A V)
    (geom : KaehlerDifferential ℝ A →ₗ[A] F),
    (∀ f Z, pair (geom (D ℝ A f)) Z = act Z f) →
    ∀ w (l : Module.Dual A (KaehlerDifferential ℝ A)),
      pair (geom w) (act.symm (linearMapEquivDerivation ℝ A l)) =
        Module.Dual.eval A _ w l := by sorry
end OMA.S_mo_237879
