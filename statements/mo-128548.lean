import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Comma.Over.Basic

namespace OMA.S_mo_128548

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.MonoidalCategory

/-- Formalization of MathOverflow 128548 (*looping and delooping spaces and categories*):
1. Delooping a monoid `M` to the one-object category `SingleObj M` and looping at
   `SingleObj.star M` recovers `M` as a monoid (`M ≃* End (SingleObj.star M)`).
2. Delooping a monoidal category `C` to the one-object bicategory `MonoidalSingleObj C` and
   looping at `MonoidalSingleObj.star C` recovers `C` via a monoidal equivalence.
3. For any group `G`, the translation category `TG := Under (SingleObj.star G)` has objects in
   bijection with `G`, a unique morphism between any two objects, and is contractible
   (`Under (SingleObj.star G) ≌ Discrete PUnit`); for any nontrivial group `G`, `TG` is NOT
   equivalent to the discrete looping `Discrete (End (SingleObj.star G))`, confirming that `EG`
   is not the looping of `BG`.
4. `TG` carries a monoidal structure whose tensor on objects is group multiplication and whose
   unit is `𝟙 (SingleObj.star G)`, so its one-object delooping bicategory
   `MonoidalSingleObj (Under (SingleObj.star G))` has 1-morphisms in bijection with `G`, a unique
   2-morphism between any pair of 1-morphisms, and loops back to `TG`.
5. The canonical forgetful functor `Under.forget (SingleObj.star G) : TG ⥤ SingleObj G` is a
   discrete opfibration realizing the universal `G`-torsor `EG → BG`. -/
theorem main :
    (∀ (M : Type) [Monoid M],
      Nonempty (M ≃* End (SingleObj.star M))) ∧
    (∀ (C : Type) [Category.{0} C] [MonoidalCategory C],
      Nonempty (EndMonoidal (MonoidalSingleObj.star C) ≌ C) ∧
      (MonoidalSingleObj.endMonoidalStarFunctor C).IsEquivalence) ∧
    (∀ (G : Type) [Group G],
      Nonempty (Under (SingleObj.star G) ≃ G) ∧
      (∀ x y : Under (SingleObj.star G), Nonempty (Unique (x ⟶ y))) ∧
      Nonempty (Under (SingleObj.star G) ≌ Discrete PUnit) ∧
      (Nontrivial G →
        ¬ Nonempty (Discrete (End (SingleObj.star G)) ≌ Under (SingleObj.star G)))) ∧
    (∀ (G : Type) [Group G],
      ∃ _inst : MonoidalCategory (Under (SingleObj.star G)),
        (∀ x y : Under (SingleObj.star G), (x ⊗ y).hom = y.hom ≫ x.hom) ∧
        (𝟙_ (Under (SingleObj.star G))).hom = 𝟙 (SingleObj.star G) ∧
        Nonempty ((MonoidalSingleObj.star (Under (SingleObj.star G)) ⟶
          MonoidalSingleObj.star (Under (SingleObj.star G))) ≃ G) ∧
        (∀ f g : MonoidalSingleObj.star (Under (SingleObj.star G)) ⟶
            MonoidalSingleObj.star (Under (SingleObj.star G)),
          Nonempty (Unique (f ⟶ g))) ∧
        Nonempty (EndMonoidal (MonoidalSingleObj.star (Under (SingleObj.star G))) ≌
          Under (SingleObj.star G))) ∧
    (∀ (G : Type) [Group G] (x : Under (SingleObj.star G))
        (g : SingleObj.star G ⟶ SingleObj.star G),
      ∃! y : Under (SingleObj.star G),
        ∃ u : x ⟶ y, (Under.forget (SingleObj.star G)).map u = g) := by
  sorry

end OMA.S_mo_128548
