import Mathlib

/-!
# Gluing schemes along open subschemes

Source: https://mathoverflow.net/questions/428636
Credit: @marcusbuffett
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_428636

/-- The charts of the glued scheme are open immersions and cover it.
Points in different charts are identified precisely by a point in the
specified overlap. In particular, gluing two affine lines along their
punctured lines by the identity leaves the two omitted origins distinct.
The universal property concerns morphisms of schemes agreeing on every
overlap. -/
theorem main :
    ∀ (D : Scheme.GlueData),
      (∀ i, IsOpenImmersion (D.ι i)) ∧
      (∀ z : D.glued, ∃ (i : D.J) (x : D.U i), D.ι i x = z) ∧
      (∀ (i j : D.J) (x : D.U i) (y : D.U j),
        D.ι i x = D.ι j y ↔ ∃ w : D.V (i, j),
          D.f i j w = x ∧ (D.t i j ≫ D.f j i) w = y) ∧
      (∀ (Y : Scheme) (g : ∀ i, D.U i ⟶ Y),
        (∀ i j, D.f i j ≫ g i = (D.t i j ≫ D.f j i) ≫ g j) →
        ∃! h : D.glued ⟶ Y, ∀ i, D.ι i ≫ h = g i) := by
  sorry

end OMA.S_mo_428636
