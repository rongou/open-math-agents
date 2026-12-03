import Mathlib

namespace OMA.S_mo_415557

open CategoryTheory

universe u

/-- MathOverflow 415557 asks whether an ordinary category of categories has a full reflective
subcategory whose adjunction unit fails to be surjective on objects at a nonempty category.
The objects of `Cat.{u, u}` are all categories small in an arbitrary universe, and its morphisms
are functors. An object property specifies a full subcategory via its inclusion `P.ι`. -/
theorem main :
    ∃ (P : ObjectProperty Cat.{u, u}) (L : Cat.{u, u} ⥤ P.FullSubcategory)
      (adj : L ⊣ P.ι) (C : Cat.{u, u}),
      Nonempty C ∧ ¬ Function.Surjective (adj.unit.app C).toFunctor.obj := by
  sorry

end OMA.S_mo_415557
