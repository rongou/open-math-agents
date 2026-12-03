import Mathlib

/-!
# MathOverflow 514816

Source: https://mathoverflow.net/questions/514816

Let `Cat^exp` be the category of small categories, with morphisms the
exponentiable functors. Is `Cat^exp` a presentable category? Does it
have presentable slices?

A functor `F : E → B` is exponentiable when the pullback functor
`Over B ⥤ Over E` has a right adjoint. (Conduché's theorem characterises
this in `Cat`.) Following standard usage (e.g. Adámek–Rosický),
"presentable" is interpreted as locally presentable.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_514816

universe v

/-- A functor is exponentiable if pulling back along it (on over-categories)
has a right adjoint. -/
def IsExponentiableFunctor {C D : Cat.{v, v}} (F : C ⟶ D) : Prop :=
  (Over.pullback F).IsLeftAdjoint

/-- The category of small categories and exponentiable functors. -/
structure CatExp where
  of : Cat.{v, v}

namespace CatExp

instance : Category.{v} CatExp.{v} where
  Hom X Y := { F : X.of ⟶ Y.of // IsExponentiableFunctor F }
  id X :=
    ⟨𝟙 X.of, by
      have : (𝟭 (Over X.of)).IsLeftAdjoint := ⟨𝟭 _, ⟨Adjunction.id⟩⟩
      exact Functor.isLeftAdjoint_of_iso (Over.pullbackId (X := X.of)).symm⟩
  comp f g :=
    ⟨f.val ≫ g.val, by
      have : (Over.pullback f.val).IsLeftAdjoint := f.property
      have : (Over.pullback g.val).IsLeftAdjoint := g.property
      have : (Over.pullback g.val ⋙ Over.pullback f.val).IsLeftAdjoint :=
        Functor.isLeftAdjoint_comp (Over.pullback g.val) (Over.pullback f.val)
      exact Functor.isLeftAdjoint_of_iso (Over.pullbackComp f.val g.val).symm⟩
  id_comp := by
    intro X Y f
    exact Subtype.ext (Category.id_comp f.val)
  comp_id := by
    intro X Y f
    exact Subtype.ext (Category.comp_id f.val)
  assoc := by
    intro W X Y Z f g h
    exact Subtype.ext (Category.assoc f.val g.val h.val)

end CatExp

/-- Question 1: is `Cat^exp` locally presentable?
Question 2: does every slice of `Cat^exp` remain locally presentable? -/
theorem main :
    IsLocallyPresentable.{v} CatExp.{v} ∧
      ∀ (X : CatExp.{v}), IsLocallyPresentable.{v} (Over X) := by
  sorry

end OMA.S_mo_514816
