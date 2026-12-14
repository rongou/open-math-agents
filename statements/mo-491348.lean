import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Characterization of monomorphisms via pullbacks

Source: https://mathoverflow.net/questions/491348, first comment on the question
("Once you have pullbacks, `Mono(X, Y)` can be defined by the condition that the pullback of `f`
along itself is an isomorphism.").

We formalize this for any small category `C` with pullbacks (`CategoryTheory.Limits.HasPullbacks C`):
a morphism `f : X ⟶ Y` is a monomorphism (`CategoryTheory.Mono f`) if and only if the pullback
projection `CategoryTheory.Limits.pullback.fst f f : pullback f f ⟶ X` is an isomorphism
(`CategoryTheory.IsIso`).

Credit: @yhay81

Not stated here: the question's main problem about free categories with finite limits and a
subobject classifier, and the remark about essentially algebraic theories.
-/

namespace OMA.S_mo_491348

open CategoryTheory CategoryTheory.Limits

/-- In a category with pullbacks, `f : X ⟶ Y` is a monomorphism iff `pullback.fst f f` is an
isomorphism. -/
theorem main :
    ∀ {C : Type} [SmallCategory C] [HasPullbacks C] {X Y : C} (f : X ⟶ Y),
      Mono f ↔ IsIso (pullback.fst f f) := by
  sorry

end OMA.S_mo_491348
