import Mathlib.CategoryTheory.Monad.Comonadicity
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# When is `Fun(X, C)` comonadic over `C` with respect to the colimit functor?

MathOverflow 332905 asks for checkable conditions under which the colimit functor
`colim : (X ⥤ C) ⥤ C` (left adjoint to the constant diagram functor `Functor.const X`)
is comonadic, especially when `X` is a groupoid and `C` is a well-behaved category.

We formalize a four-part answer in native Mathlib category theory:
1. **Exact Barr–Beck comonadicity criterion**: for any small category `J` and any
   category `C` having `J`-shaped colimits and equalizers, `colim : (J ⥤ C) ⥤ C` is
   comonadic if and only if `colim` reflects isomorphisms and preserves equalizers of
   `colim`-cosplit pairs.
2. **Coreflexive sufficient criterion**: if `C` has `J`-shaped colimits and coreflexive
   equalizers, and `colim : (J ⥤ C) ⥤ C` reflects isomorphisms and preserves coreflexive
   equalizers, then `colim` is comonadic.
3. **Positive discrete case in `Type`**: for every type `X`, the colimit (coproduct)
   functor `colim : (Discrete X ⥤ Type) ⥤ Type` is comonadic.
4. **Failure for connected groupoids (`BC₂`)**: for the two-element group
   `G = Equiv.Perm Bool`, the 1-categorical colimit functor
   `colim : (SingleObj G ⥤ C) ⥤ C` fails to be comonadic both for `C = Type` (where
   taking `G`-orbits collapses the free `G`-set onto a point) and for `C = ModuleCat K`
   over any field `K` of characteristic not equal to `2` (where taking `G`-coinvariants
   kills the sign representation, so `colim` fails to reflect isomorphisms).
-/

namespace OMA.S_mo_332905

open CategoryTheory CategoryTheory.Limits

theorem main :
    (∀ (J : Type) [SmallCategory J] (C : Type 1) [Category.{0} C]
      [HasColimitsOfShape J C] [HasEqualizers C],
      Nonempty (ComonadicLeftAdjoint (colim : (J ⥤ C) ⥤ C)) ↔
        (colim : (J ⥤ C) ⥤ C).ReflectsIsomorphisms ∧
        ∀ ⦃A B : J ⥤ C⦄ (f g : A ⟶ B),
          (colim : (J ⥤ C) ⥤ C).IsCosplitPair f g →
            PreservesLimit (parallelPair f g) (colim : (J ⥤ C) ⥤ C)) ∧
    (∀ (J : Type) [SmallCategory J] (C : Type 1) [Category.{0} C]
      [HasColimitsOfShape J C] [HasCoreflexiveEqualizers C],
      (colim : (J ⥤ C) ⥤ C).ReflectsIsomorphisms →
      (∀ ⦃A B : J ⥤ C⦄ (f g : A ⟶ B),
        IsCoreflexivePair f g →
          PreservesLimit (parallelPair f g) (colim : (J ⥤ C) ⥤ C)) →
      Nonempty (ComonadicLeftAdjoint (colim : (J ⥤ C) ⥤ C))) ∧
    (∀ (X : Type),
      Nonempty (ComonadicLeftAdjoint (colim : (Discrete X ⥤ Type) ⥤ Type))) ∧
    (¬ Nonempty (ComonadicLeftAdjoint (colim : (SingleObj (Equiv.Perm Bool) ⥤ Type) ⥤ Type)) ∧
      ∀ (K : Type) [Field K] [NeZero (2 : K)],
        ¬ Nonempty (ComonadicLeftAdjoint
          (colim : (SingleObj (Equiv.Perm Bool) ⥤ ModuleCat K) ⥤ ModuleCat K))) := by
  sorry

end OMA.S_mo_332905
