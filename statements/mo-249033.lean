import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.CategoryTheory.Shift.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Data.Finset.Basic

/-!
# Triangulated category with finitely many indecomposables and all objects have period 4

Source: https://mathoverflow.net/questions/249033
Credit: @TeranUpchurch

Let a triangulated category always mean `k`-linear over a field `k`, locally finite, and
Krull-Schmidt. The source asks three questions:
1. Is there a list of triangulated categories with finitely many indecomposables where all objects
   have period at most 4?
2. Is there such a triangulated category which is not isomorphic to the stable category of a
   selfinjective representation-finite algebra?
3. Is there such a triangulated category with the property that `S^4` is not isomorphic to the
   identity, where `S` is the suspension functor?

Here we formalize the third question (a concrete existence question): whether there exists a
field `k` and a `k`-linear, locally finite, Krull-Schmidt triangulated category `C` with finitely
many indecomposables (up to isomorphism) such that every object `X` has period at most `4`
(i.e. `X⟦d⟧ ≅ X` for some `1 ≤ d ≤ 4`), yet `shiftFunctor C 4` is not naturally isomorphic to the
identity functor `𝟭 C`.

Note: since `C` has finitely many indecomposables up to isomorphism, local finiteness in the
sense of representation theory (Hom-finiteness plus each indecomposable having nonzero Hom to/from
only finitely many indecomposables) is equivalent to Hom-finiteness (`FiniteDimensional k (X ⟶ Y)`).
-/

namespace OMA.S_mo_249033

open CategoryTheory CategoryTheory.Limits

/-- A category `C` linear over a field `k` is locally finite (Hom-finite) if every Hom-space is
finite-dimensional over `k`. -/
def LocallyFinite (k : Type) [Field k] (C : Type) [Category.{0} C] [Preadditive C]
    [Linear k C] : Prop :=
  ∀ X Y : C, FiniteDimensional k (X ⟶ Y)

/-- An object `X` in an additive category is indecomposable if it is nonzero and cannot be
written as a biproduct of two nonzero objects. -/
def IsIndecomposable (C : Type) [Category.{0} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] (X : C) : Prop :=
  ¬ IsZero X ∧ ∀ Y Z : C, Nonempty (X ≅ Y ⊞ Z) → IsZero Y ∨ IsZero Z

/-- A `Preadditive` category with finite biproducts is Krull-Schmidt if every object is
isomorphic to a finite biproduct of indecomposables and every indecomposable has a local
endomorphism ring. -/
def IsKrullSchmidt (C : Type) [Category.{0} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] [HasFiniteBiproducts C] : Prop :=
  (∀ X : C, ∃ (n : ℕ) (f : Fin n → C),
    (∀ i, IsIndecomposable C (f i)) ∧ Nonempty (X ≅ ⨁ f)) ∧
  (∀ X : C, IsIndecomposable C X → IsLocalRing (End X))

/-- A category has finitely many indecomposables (up to isomorphism) if there is a finite set of
objects representing every isomorphism class of indecomposable objects. -/
def HasFinitelyManyIndecomposables (C : Type) [Category.{0} C] [Preadditive C] [HasZeroObject C]
    [HasBinaryBiproducts C] : Prop :=
  ∃ S : Finset C, ∀ X : C, IsIndecomposable C X → ∃ Y ∈ S, Nonempty (X ≅ Y)

/-- An object `X` has period at most `N` if `X⟦d⟧ ≅ X` for some `1 ≤ d ≤ N`. -/
def HasPeriodAtMost (C : Type) [Category.{0} C] [HasShift C ℤ] (X : C) (N : ℕ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ d ≤ N ∧ Nonempty (X⟦(d : ℤ)⟧ ≅ X)

/-- There exists a field `k` and a `k`-linear, locally finite, Krull-Schmidt triangulated
category `C` with finitely many indecomposables where every object has period at most `4`,
such that `S^4` (`shiftFunctor C 4`) is not isomorphic to the identity functor. -/
theorem main :
    ∃ (k : Type) (_ : Field k)
      (C : Type) (_ : Category.{0} C)
      (_ : Preadditive C) (_ : Linear k C)
      (_ : HasZeroObject C) (_ : HasBinaryBiproducts C) (_ : HasFiniteBiproducts C)
      (_ : HasShift C ℤ)
      (_ : ∀ n : ℤ, Functor.Additive (shiftFunctor C n))
      (_ : ∀ n : ℤ, Functor.Linear k (shiftFunctor C n))
      (_ : Pretriangulated C) (_ : IsTriangulated C),
      LocallyFinite k C ∧
      IsKrullSchmidt C ∧
      HasFinitelyManyIndecomposables C ∧
      (∀ X : C, HasPeriodAtMost C X 4) ∧
      IsEmpty (shiftFunctor C (4 : ℤ) ≅ 𝟭 C) := by
  sorry

end OMA.S_mo_249033
