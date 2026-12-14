import Mathlib

/-!
# Categorical solvability and virtual solvability

Source: https://math.stackexchange.com/questions/2994725 (Shaun).

The question asks for a construction applicable in other categories that recovers
the usual properties in the category of groups. In a category with zero
morphisms, choose a class of objects to serve as the successive quotients and an
object to detect finiteness. An object is solvable if it is obtained from a zero
object by finitely many extensions by objects of the chosen class. An object is
virtually solvable if it has a solvable kernel with quotient detected as finite
by the chosen object. Finiteness means that the set of morphisms from the
chosen object to the quotient is finite.

For groups, the quotient class is the essential image of the inclusion of
commutative groups and the object detecting finiteness is free on one generator.
The two equivalences verify that this construction recovers solvability and
virtual solvability, including when the finite-index subgroup in the usual
definition is not normal.
-/

namespace OMA.S_mse_2994725

open CategoryTheory CategoryTheory.Limits

universe u v

/-- The universal property of a kernel inclusion. -/
def IsKernelInclusion {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    {K X Q : C} (i : K ⟶ X) (q : X ⟶ Q) : Prop :=
  ∃ w : i ≫ q = 0, Nonempty (IsLimit (KernelFork.ofι i w))

/-- Closure of the zero objects under extensions with quotients in `A`. -/
inductive CategoricalSolvable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    (A : C → Prop) : C → Prop
  | zero {X : C} : IsZero X → CategoricalSolvable A X
  | extension {K X Q : C} (i : K ⟶ X) (q : X ⟶ Q) :
      IsKernelInclusion i q → Epi q → A Q →
      CategoricalSolvable A K → CategoricalSolvable A X

/-- Existence of a solvable kernel with a quotient having finitely many maps from `P`. -/
def CategoricalVirtuallySolvable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    (A : C → Prop) (P X : C) : Prop :=
  ∃ (K Q : C) (i : K ⟶ X) (q : X ⟶ Q),
    IsKernelInclusion i q ∧ Epi q ∧ Finite (P ⟶ Q) ∧ CategoricalSolvable A K

/-- The essential image of the inclusion of commutative groups. -/
def AbelianQuotient (X : GrpCat.{u}) : Prop :=
  ∃ A : CommGrpCat.{u}, Nonempty ((forget₂ CommGrpCat GrpCat).obj A ≅ X)

/-- The free group on one generator. -/
abbrev GroupProbe : GrpCat.{u} := GrpCat.of (FreeGroup PUnit.{u + 1})

/-- Zero morphisms in the category of groups are the trivial homomorphisms. -/
scoped instance groupZeroMorphisms : HasZeroMorphisms GrpCat.{u} where
  zero X Y := ⟨GrpCat.ofHom (1 : X →* Y)⟩
  comp_zero _ _ := GrpCat.ext (fun _ => rfl)
  zero_comp := by
    intro X Y Z f
    exact GrpCat.ext (fun _ => map_one f.hom)

/-- The categorical definitions recover both of the usual group properties. -/
theorem main :
    ∀ X : GrpCat.{u},
      (CategoricalSolvable AbelianQuotient X ↔ Group.IsSolvable X) ∧
      (CategoricalVirtuallySolvable AbelianQuotient GroupProbe X ↔
        ∃ H : Subgroup X, H.FiniteIndex ∧ Group.IsSolvable H) := by
  sorry

end OMA.S_mse_2994725
