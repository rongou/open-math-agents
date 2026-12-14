import Mathlib

namespace OMA.S_mo_263291

open CategoryTheory

/-- An action of a groupoid `M` on a bundle of Lie algebras `E` over `M` (given as a groupoid
morphism into the frame groupoid `Gl(E)` of fiberwise linear isomorphisms) preserves the fiberwise
Lie bracket if and only if it lifts to a groupoid morphism into the Lie-automorphism groupoid
`Aut_Lie(E)`. -/
theorem main :
    ∀ (R : Type) [CommRing R]
      (M : Type) [Groupoid.{0} M]
      (E : M → Type) [∀ x, LieRing (E x)] [∀ x, LieAlgebra R (E x)]
      (act : ∀ {x y : M}, (x ⟶ y) → (E x ≃ₗ[R] E y))
      (_act_id : ∀ x, act (𝟙 x) = LinearEquiv.refl R (E x))
      (_act_comp : ∀ {x y z : M} (f : x ⟶ y) (g : y ⟶ z),
        act (f ≫ g) = (act f).trans (act g)),
      (∀ {x y : M} (f : x ⟶ y) (u v : E x),
        act f (Bracket.bracket u v) = Bracket.bracket (act f u) (act f v)) ↔
      ∃ (lieAct : ∀ {x y : M}, (x ⟶ y) → LieEquiv R (E x) (E y)),
        (∀ x, lieAct (𝟙 x) = LieEquiv.refl) ∧
        (∀ {x y z : M} (f : x ⟶ y) (g : y ⟶ z),
          lieAct (f ≫ g) = (lieAct f).trans (lieAct g)) ∧
        (∀ {x y : M} (f : x ⟶ y), (lieAct f).toLinearEquiv = act f) := by
  sorry

end OMA.S_mo_263291
