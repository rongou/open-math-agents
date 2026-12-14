import Mathlib

/-!
# Projectives and injectives in hom-finite abelian categories

Source: https://mathoverflow.net/questions/508173
Asked by kevkev1695.
Credit: @evnsnclr

Q1 asks whether the full subcategory of projective objects is equivalent to the full
subcategory of injective objects in every essentially small abelian category over a
field with enough projectives and injectives and finite-dimensional Hom spaces.

The opening sentence uses an arbitrary field and an essentially small abelian
k-category. This is expressed by `Field k`, `Abelian C`, and `CategoryTheory.Linear k C`,
with `EssentiallySmall.{s} C` meaning equivalence to a small category in universe `s`.
The field, objects, morphisms, and small model have independent universe parameters.
The same sentence supplies `EnoughProjectives C` and `EnoughInjectives C` and requires
`FiniteDimensional k (X ⟶ Y)` for every ordered pair of objects.
Q1 names the projective and injective subcategories, taken here to be full, and asks
for existence of an ordinary categorical equivalence, expressed using `Nonempty`.

Not stated here: Q2 asks about the additional hypothesis of enough simples. Q1 is
the general question named by the title.

As a numerical check on the answer's diagrams, over the field with two elements
we enumerated natural transformations on the chain from −3 through 3 with
tail cutoffs from −2 through 2. All 72 Hom counts within the two families,
each including the constant diagram, agreed with the interval endpoint criterion.
For source support `[a,b]` and target support `[c,d]`, this predicts two maps when
`c ≤ a ≤ d ≤ b`, and one map otherwise.
Each right tail had two maps to the constant diagram and one in reverse.
Each left tail had one map to the constant diagram and two in reverse.
-/

namespace OMA.S_mo_508173

open CategoryTheory

universe w u v s

theorem main :
    ∀ (k : Type w) [Field k] (C : Type u) [Category.{v} C]
      [EssentiallySmall.{s} C] [Abelian C] [CategoryTheory.Linear k C]
      [EnoughProjectives C] [EnoughInjectives C],
      (∀ X Y : C, FiniteDimensional k (X ⟶ Y)) →
      Nonempty ((isProjective C).FullSubcategory ≌ (isInjective C).FullSubcategory) := by
  sorry

end OMA.S_mo_508173

