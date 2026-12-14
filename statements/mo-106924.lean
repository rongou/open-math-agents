import Mathlib

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MorphismProperty

namespace OMA.S_mo_106924

universe u

/-- The size and functorial factorization conditions in Hovey's convention for model categories.
The objects of C may lie in a larger universe than its hom types. -/
structure HoveyConditions.{s, v, w} (C : Type v) [Category.{w} C] (M : ModelCategory C) : Prop where
  localSmall : LocallySmall.{s} C
  limits : HasLimitsOfSize.{s, s} C
  colimits : HasColimitsOfSize.{s, s} C
  factorTrivialCofibration : letI := M
    HasFunctorialFactorization (trivialCofibrations C) (fibrations C)
  factorTrivialFibration : letI := M
    HasFunctorialFactorization (cofibrations C) (trivialFibrations C)

/-- Does the category of all endofunctors on a model category admit a model structure with
pointwise weak equivalences? The target can use either the original universe of small sets
or the larger universe containing the object type of C. -/
theorem main :
    ∀ (C : Type (u + 1)) [Category.{u} C] (M : ModelCategory C), HoveyConditions.{u} C M →
      ∃ N : ModelCategory (C ⥤ C),
        (HoveyConditions.{u} (C ⥤ C) N ∨ HoveyConditions.{u + 1} (C ⥤ C) N) ∧
        ∀ (F G : C ⥤ C) (α : F ⟶ G),
          N.categoryWithWeakEquivalences.weakEquivalences α ↔
            ∀ c : C, M.categoryWithWeakEquivalences.weakEquivalences (α.app c) := by sorry

end OMA.S_mo_106924
