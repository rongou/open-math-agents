import Mathlib

/-!
# When is the product of an infinite family of simplicial sets also a homotopy product?

Source: https://mathoverflow.net/questions/182399
Credit: @marcusbuffett
-/

namespace OMA.S_mo_182399

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

/-- Two simplicial sets related by maps that are inverse up to simplicial homotopy. -/
def SimpliciallyEquivalent (X Y : SSet.{0}) : Prop :=
  ∃ (f : X ⟶ Y) (g : Y ⟶ X),
    Nonempty (SSet.Homotopy (f ≫ g) (𝟙 X)) ∧
    Nonempty (SSet.Homotopy (g ≫ f) (𝟙 Y))

/-- The ordinary product computes a homotopy product when each factor admits
a simplicial homotopy equivalence to a Kan complex. More precisely, the
comparison to the product of these fibrant models is itself a simplicial
homotopy equivalence, and the product of the models is Kan. -/
theorem main :
    ∀ (I : Type) (X Y : I → SSet.{0}),
      (∀ i, SSet.KanComplex (Y i)) →
      (∀ i, SimpliciallyEquivalent (X i) (Y i)) →
      SSet.KanComplex (∏ᶜ Y) ∧ SimpliciallyEquivalent (∏ᶜ X) (∏ᶜ Y) := by sorry

end OMA.S_mo_182399
