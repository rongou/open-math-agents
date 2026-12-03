import Mathlib

/-!
# MathOverflow 503402

Source: https://mathoverflow.net/questions/503402

Let `Ch(ℤ)` be the category of (here, nonnegatively graded) chain complexes
of abelian groups. For a groupoid `G`, write `Chn_G` for the category of
functors `G → Ch(ℤ)`. These assemble into a functor
`Chn_(-) : Grpdᵒᵖ ⥤ Cat`, sending a functor `f : G ⥤ H` to precomposition
`f^*`. The category `Chn` is the Grothendieck construction of this functor:
objects are pairs `(G, A)` with `A` a chain complex over `G`, and a morphism
`(G, A) → (H, B)` is a pair `(f, α)` with `f : G ⥤ H` and `α : A ⟶ f^* B`.

Is `Chn` cartesian closed?

The source notes that the choice of non-negative versus unbounded
complexes should not matter; we use the non-negative indexing of the
question. Mathlib's former `CartesianClosed` class has been replaced by
data-carrying `CartesianMonoidalCategory` and `MonoidalClosed`
instances; the statement below uses the corresponding property
(finite products, and each functor `A ⨯ -` has a right adjoint).
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_503402

/-- Nonnegatively graded chain complexes of abelian groups. -/
abbrev ChAb := ChainComplex AddCommGrpCat.{0} ℕ

/-- The functor `Chn_(-) : Grpdᵒᵖ ⥤ Cat`. -/
def chnFunctor : Grpd.{0, 0}ᵒᵖ ⥤ Cat where
  obj G := Cat.of (G.unop ⥤ ChAb)
  map {G H} f := ((Functor.whiskeringLeft H.unop G.unop ChAb).obj f.unop).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Grothendieck construction of `Chn_(-)`. -/
abbrev Chn := Grothendieck chnFunctor

/-- A category is cartesian closed when it has finite products and every
object is exponentiable. -/
def IsCartesianClosed (C : Type*) [Category C] : Prop :=
  ∃ _ : HasFiniteProducts C, ∀ A : C, (prod.functor.obj A).IsLeftAdjoint

theorem main : IsCartesianClosed Chn := by
  sorry

end OMA.S_mo_503402
