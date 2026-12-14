import Mathlib

/-!
# How to define 0-sphere in a category with zero object?

Source: https://mathoverflow.net/questions/312804
Credit: @marcusbuffett
-/

namespace OMA.S_mo_312804

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

/-- The basepoint inclusion into the coproduct of two points. -/
noncomputable abbrev pointedSphere {C : Type*} [Category C] [HasTerminal C]
    [HasBinaryCoproducts C] : Under (⊤_ C) :=
  Under.mk (coprod.inl : (⊤_ C) ⟶ (⊤_ C) ⨿ (⊤_ C))

/-- In the pointed category the designated point is fixed and a map from the
zero-sphere consists of freely selecting one additional point. -/
theorem main : ∀ {C : Type*} [Category C] [HasTerminal C] [HasBinaryCoproducts C],
    IsZero (Under.mk (𝟙 (⊤_ C))) ∧
    ∃ e : ∀ X : Under (⊤_ C), (pointedSphere ⟶ X) ≃ ((⊤_ C) ⟶ X.right),
      ∀ {X Y : Under (⊤_ C)} (f : X ⟶ Y) (u : pointedSphere ⟶ X),
        e Y (u ≫ f) = e X u ≫ f.right := by
  sorry

end OMA.S_mo_312804
