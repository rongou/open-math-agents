import Mathlib

/-! Source: https://mathoverflow.net/questions/337098 -/

namespace OMA.S_mo_337098

open CategoryTheory

/-- For a saturated class admitting a left or right calculus of fractions, isomorphic localized objects are connected by a two-arrow zigzag of weak equivalences. -/
theorem main : ∀ {C D : Type} [Category C] [Category D] (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W],
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (L.map f) → W f) →
    ∀ X Y : C,
    ([W.HasLeftCalculusOfFractions] →
      (Nonempty (L.obj X ≅ L.obj Y) ↔ ∃ (Z : C) (f : X ⟶ Z) (g : Y ⟶ Z), W f ∧ W g)) ∧
    ([W.HasRightCalculusOfFractions] →
      (Nonempty (L.obj X ≅ L.obj Y) ↔ ∃ (Z : C) (f : Z ⟶ X) (g : Z ⟶ Y), W f ∧ W g)) := by sorry

end OMA.S_mo_337098
