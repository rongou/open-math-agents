import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Type A and type T objects in categories with an initial object and binary products

Source: https://mathoverflow.net/questions/254464 (question body: Freyd's dichotomy between
type A objects, where `π_X : X × 0 ⟶ X` is an isomorphism, and type T objects, where
`π_0 : X × 0 ⟶ 0` is an isomorphism, in a category with an initial object `0`).

Conventions: for a small category `C` (`Type`, with `Category.{0, 0} C`, `HasInitial C`, and
`HasBinaryProducts C`), `⊥_ C` denotes the chosen initial object `Limits.initial C`, `X ⨯ ⊥_ C`
the binary product, and `prod.fst` / `prod.snd` the projections. We state:
1. If every object `X : C` is of type A (`IsIso (prod.fst : X ⨯ ⊥_ C ⟶ X)`), then `⊥_ C` is
   terminal (every `X` has a unique morphism to `⊥_ C`, so `⊥_ C` is a zero object).
2. If every object `X : C` is of type T (`IsIso (prod.snd : X ⨯ ⊥_ C ⟶ ⊥_ C)`), then `⊥_ C` is
   strict initial (every morphism `X ⟶ ⊥_ C` is an isomorphism).

Credit: @yhay81

Not stated here: the full axioms of Freyd's AT categories, their equivalence with abelian
categories and topoi, and the main question on lifting Freyd's observations to ∞-categories.
-/

namespace OMA.S_mo_254464

open CategoryTheory CategoryTheory.Limits

/-- In a category with an initial object `⊥_ C` and binary products:
(1) if `prod.fst : X ⨯ ⊥_ C ⟶ X` is an isomorphism for all `X`, then `⊥_ C` is terminal;
(2) if `prod.snd : X ⨯ ⊥_ C ⟶ ⊥_ C` is an isomorphism for all `X`, then `⊥_ C` is strict
initial (every morphism into `⊥_ C` is an isomorphism). -/
theorem main :
    ∀ (C : Type) [Category.{0, 0} C] [HasInitial C] [HasBinaryProducts C],
      ((∀ X : C, IsIso (prod.fst : X ⨯ ⊥_ C ⟶ X)) →
        ∀ X : C, Nonempty (Unique (X ⟶ ⊥_ C))) ∧
      ((∀ X : C, IsIso (prod.snd : X ⨯ ⊥_ C ⟶ ⊥_ C)) →
        ∀ (X : C) (f : X ⟶ ⊥_ C), IsIso f) := by
  sorry

end OMA.S_mo_254464
