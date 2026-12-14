import Mathlib

/-!
# Topologies (and sheaves) on Cat and CAT (adjoint and monadic functors in part 3)

Source: https://mathoverflow.net/questions/49475 (David Roberts, 15 December 2010)
Credit: @sobrien032

Part 3 asks: “Do any of these (or any others you can think of) form pretopologies?
Are their categories of sheaves interesting at all?” The proposals immediately
preceding it include “functors with left (or right) adjoints, monadic functors”.

Scope: narrower than the question. main asks whether any of the three adjoint-functor classes or the class of monadic functors in part 3 forms a pretopology of singleton covers. The other proposed classes, the sheaves, and parts 1 and 2 are outside its scope.

`main` states that at least one of these four classes gives a Grothendieck pretopology of
singleton covers.

For a universe `u`, Mathlib's `Cat.{u, u}` is the ordinary category of categories with
objects and morphisms in `Type u`, and with functors as arrows. A larger choice of `u`
models the question's `CAT` relative to its small `Cat`. The statement is universe-polymorphic.
We use ordinary pullbacks. The disproof uses a poset as the base category, where every
isomorphism is an identity, so the iso-comma pullback gives the same example.

A functor with a left adjoint satisfies `Functor.IsRightAdjoint`, and a functor with a
right adjoint satisfies `Functor.IsLeftAdjoint`. We test both proposed classes separately
and also their union, with “or” inclusive. A monadic functor has a left adjoint for
which the comparison with the Eilenberg–Moore category is an equivalence, as in
Mathlib's `MonadicRightAdjoint`. A singleton pretopology for a class has as its
covering families exactly the singleton presieves whose arrow is in the class. The other
classes and the questions about sheaves and the canonical pretopology are separate problems.
-/

namespace OMA.S_mo_49475

open CategoryTheory

universe u

/-- The functor admits a left adjoint. -/
def admitsLeftAdjoint : MorphismProperty Cat.{u, u} :=
  fun _ _ f => f.toFunctor.IsRightAdjoint

/-- The functor admits a right adjoint. -/
def admitsRightAdjoint : MorphismProperty Cat.{u, u} :=
  fun _ _ f => f.toFunctor.IsLeftAdjoint

/-- The functor is a monadic right adjoint. -/
def isMonadic : MorphismProperty Cat.{u, u} :=
  fun _ _ f => Nonempty (MonadicRightAdjoint f.toFunctor)

/-- The covering families are precisely the singleton presieves from the given class. -/
def FormsSingletonPretopology (P : MorphismProperty Cat.{u, u}) : Prop :=
  ∃ J : Pretopology Cat.{u, u}, ∀ (X : Cat.{u, u}) (R : Presieve X),
    R ∈ J X ↔ ∃ (Y : Cat.{u, u}) (f : Y ⟶ X), R = Presieve.singleton f ∧ P f

theorem main :
    FormsSingletonPretopology admitsLeftAdjoint.{u} ∨
    FormsSingletonPretopology admitsRightAdjoint.{u} ∨
    FormsSingletonPretopology (admitsLeftAdjoint.{u} ⊔ admitsRightAdjoint.{u}) ∨
    FormsSingletonPretopology isMonadic.{u} := by
  sorry

end OMA.S_mo_49475
