import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# finite limit sketches with specified maps

Source: https://mathoverflow.net/questions/43909 (comment by Hurkyl on unanswered question).
Credit: @yhay81

The question asks about finite limit sketches where certain arrows are sent to specified classes
of arrows, remarking on the case of monomorphisms when they are expressible by universal
properties. The comment by Hurkyl points out that monomorphisms are always expressible by a
universal property: in any category `C`, a morphism `f : X ⟶ Y` is monic (`Mono f`) if and only
if the commutative square with top and left arrows `𝟙 X` and bottom and right arrows `f` is a
pullback square (`IsPullback (𝟙 X) (𝟙 X) f f`).

Not stated here: finite limit sketches, models of sketches, or stronger classes of monomorphisms
such as regular or strong monomorphisms.
-/

namespace OMA.S_mo_43909

open CategoryTheory

/-- In any category, a morphism `f : X ⟶ Y` is a monomorphism if and only if the square with
`𝟙 X, 𝟙 X` on top/left and `f, f` on bottom/right is a pullback square. -/
theorem main :
    ∀ (C : Type) [SmallCategory C] {X Y : C} (f : X ⟶ Y),
      Mono f ↔ IsPullback (𝟙 X) (𝟙 X) f f := by
  sorry

end OMA.S_mo_43909
