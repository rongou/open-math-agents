import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Characterization of monomorphisms via self-pullback squares

Source: https://mathoverflow.net/questions/511111, question body
("`Im(f) → X` is a monomorphism (in the sense `Im(f) = Im(f) ×_X Im(f)`)").

We formalize the 1-categorical characterization for any small category `C` and morphism
`m : A ⟶ X`: `m` is a monomorphism (`CategoryTheory.Mono m`) if and only if the square with
top and left arrows `𝟙 A : A ⟶ A` and bottom and right arrows `m : A ⟶ X` is a pullback square
(`CategoryTheory.IsPullback (𝟙 A) (𝟙 A) m m`).

Credit: @yhay81

Not stated here: higher topos theory semi-toposes, locally cartesian closed `∞`-categories,
and the Čech nerve realization argument.
-/

namespace OMA.S_mo_511111

open CategoryTheory

/-- In any category, `m : A ⟶ X` is a monomorphism iff the square with top/left arrows `𝟙 A`
and bottom/right arrows `m` is a pullback square. -/
theorem main :
    ∀ {C : Type} [SmallCategory C] {A X : C} (m : A ⟶ X),
      Mono m ↔ IsPullback (𝟙 A) (𝟙 A) m m := by
  sorry

end OMA.S_mo_511111
