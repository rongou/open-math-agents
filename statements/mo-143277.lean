import Mathlib

/-!
# Preservation of regularity when inverting morphisms

Source: https://mathoverflow.net/questions/143277
Credit: @markbentzjr

The question asks: starting with a regular category `C` and a class of morphisms in it
admitting a right calculus of fractions, is the resulting category of fractions again a
regular category?

## Conventions

* "Right calculus of fractions" is Mathlib's `MorphismProperty.HasRightCalculusOfFractions`,
  which extends `MorphismProperty.IsMultiplicative` (so the inverted class is already
  required to be multiplicative) and adds the fraction-completing and equalizer axioms of
  the Gabriel–Zisman calculus of fractions.
* The category of fractions is Mathlib's localization `W.Localization`, the universal
  category obtained from `C` by formally inverting the morphisms in `W`.
* Regularity is Mathlib's `CategoryTheory.Regular`: the category has finite limits, every
  kernel pair has a coequalizer, and regular epimorphisms are stable under base change.
* The statement is formulated at fixed universes `u`, `v`; the question does not depend on
  the universe level.
-/

universe u v

namespace OMA.S_mo_143277

open CategoryTheory

/-- For every regular category `C` and every morphism property `W` in `C` admitting a right
calculus of fractions, the category of fractions `W.Localization` is regular. -/
def RegularLocalizationOfRightFractions : Prop :=
  ∀ (C : Type u) [Category.{v} C] [CategoryTheory.Regular C]
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions],
    CategoryTheory.Regular W.Localization

/-- Starting with a regular category, having a right calculus of fractions in it, is the
resulting category of fractions regular? -/
theorem main : RegularLocalizationOfRightFractions := by
  sorry

end OMA.S_mo_143277
