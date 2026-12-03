import Mathlib

/-!
# Adjoints to the forgetful functor from the 2-category of monads

Source: https://mathoverflow.net/questions/413724
Credit: @harryxo

The question asks whether the forgetful 2-functor from lax functors from the terminal
2-category to Cat, with lax transformations, has a left or a right adjoint.
The proposed adjoint sends each category to its identity monad.

Formalization notes

* This formalizes the question about Cat in the first part of the post. The categories
  and their morphisms range over any common universe.
* A monad is a Mathlib lax functor from the terminal locally discrete bicategory.
  The scoped lax instances supply lax transformations and their modifications.
* Evaluation at the sole object is the forgetful 2-functor on hom categories.
  We use the hom-category universal property of a 2-adjoint. An isomorphism
  of categories is expressed as an equivalence bijective on objects.
* The first conjunct gives the right universal property for the identity monad,
  with identity counit. The second rules out left universal arrows at all objects
  taken together, as required for a left adjoint.
-/

namespace OMA.S_mo_413724

open CategoryTheory Bicategory
open scoped Lax.LaxTrans

universe u

abbrev TerminalTwo := LocallyDiscrete (Discrete (PUnit : Type))

def point : TerminalTwo := ⟨⟨PUnit.unit⟩⟩

abbrev Monads := LaxFunctor TerminalTwo Cat.{u, u}

abbrev asLax (X : Cat.{u, u}) (T : Monad X) : Monads.{u} where
  obj _ := X
  map _ := Cat.Hom.ofFunctor T.toFunctor
  map₂ _ := 𝟙 _
  map₂_comp := by
    intros
    exact (Category.id_comp _).symm
  mapId _ := Cat.Hom₂.ofNatTrans T.η
  mapComp _ _ := Cat.Hom₂.ofNatTrans T.μ
  mapComp_naturality_left := by
    intros
    apply Cat.Hom₂.ext
    ext x
    change T.μ.app x ≫ 𝟙 _ = T.map (𝟙 _) ≫ T.μ.app x
    simp
  mapComp_naturality_right := by
    intros
    apply Cat.Hom₂.ext
    ext x
    change T.μ.app x ≫ 𝟙 _ = 𝟙 _ ≫ T.μ.app x
    simp
  map₂_associator := by
    intros
    apply Cat.Hom₂.ext
    ext x
    dsimp [Cat.bicategory, Cat.Hom.instCategory, Functor.associator, NatTrans.toCatHom₂]
    simpa using T.assoc x
  map₂_leftUnitor := by
    intros
    apply Cat.Hom₂.ext
    ext x
    dsimp [Cat.bicategory, Cat.Hom.instCategory, Functor.leftUnitor, NatTrans.toCatHom₂]
    simp
  map₂_rightUnitor := by
    intros
    apply Cat.Hom₂.ext
    ext x
    dsimp [Cat.bicategory, Cat.Hom.instCategory, Functor.rightUnitor, NatTrans.toCatHom₂]
    simp

abbrev trivial (X : Cat.{u, u}) : Monads.{u} := asLax X (Monad.id X)

def forgetHom (M N : Monads.{u}) : (M ⟶ N) ⥤ (M.obj point ⟶ N.obj point) where
  obj f := f.app point
  map α := α.as.app point
  map_id _ := rfl
  map_comp _ _ := rfl

def HomIso {C D : Type*} [Category C] [Category D] (F : C ⥤ D) : Prop :=
  F.IsEquivalence ∧ Function.Bijective F.obj

theorem main :
    (∀ (M : Monads.{u}) (X : Cat.{u, u}), HomIso (forgetHom M (trivial X))) ∧
    ¬ (∀ X : Cat.{u, u}, ∃ (M : Monads.{u}) (i : X ⟶ M.obj point),
      ∀ N : Monads.{u}, HomIso (forgetHom M N ⋙ Bicategory.precomp (N.obj point) i)) := by
  sorry

end OMA.S_mo_413724
