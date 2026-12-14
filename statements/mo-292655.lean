import Mathlib

namespace OMA.S_mo_292655

open CategoryTheory CategoryTheory.Triangulated

universe u v w

noncomputable instance (Λ : Type v) [Ring Λ] :
    HasDerivedCategory.{max (w + 1) v} (ModuleCat.{w} Λᵐᵒᵖ) :=
  HasDerivedCategory.standard _

noncomputable abbrev ModuleDerivedCategory (Λ : Type v) [Ring Λ] :=
  DerivedCategory (ModuleCat.{max u v} Λᵐᵒᵖ)

def BoundedFiniteCohomology (Λ : Type v) [Ring Λ] :
    ObjectProperty (ModuleDerivedCategory.{u, v} Λ) :=
  fun X =>
    (DerivedCategory.TStructure.t : TStructure (ModuleDerivedCategory.{u, v} Λ)).bounded X ∧
    ∀ j : ℤ, Module.Finite Λᵐᵒᵖ
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} Λᵐᵒᵖ) j).obj X)

def IsHereditary (Λ : Type v) [Ring Λ] : Prop :=
  ∀ M : ModuleCat.{max u v} Λᵐᵒᵖ, projectiveDimension M ≤ 1

def ThicklyGenerates {C : Type*} [Category C] [Limits.HasZeroObject C] [Preadditive C]
    [HasShift C ℤ] [∀ j : ℤ, (shiftFunctor C j).Additive] [Pretriangulated C]
    (D : ObjectProperty C) {n : ℕ} (S : Fin n → C) : Prop :=
  ∀ P : ObjectProperty C, P.IsTriangulated → P.IsStableUnderRetracts →
    (∀ i, P (S i)) → D ≤ P

def IsSimpleMindedCollection (k : Type u) [Field k] (Λ : Type v)
    [Ring Λ] [Algebra k Λ] {n : ℕ} (S : Fin n → ModuleDerivedCategory.{u, v} Λ) : Prop :=
  (∀ i, BoundedFiniteCohomology Λ (S i)) ∧
  (∀ i j (m : ℤ), m < 0 → Subsingleton (S i ⟶ (S j)⟦m⟧)) ∧
  (∀ i j, i ≠ j → Subsingleton (S i ⟶ S j)) ∧
  (∀ i, Module.finrank k (S i ⟶ S i) = 1) ∧
  ThicklyGenerates (BoundedFiniteCohomology Λ) S

/--
Source: https://mathoverflow.net/questions/292655, asked by Ying Zhou.

Every member of a simple-minded collection in the bounded derived category of
a hereditary algebra over an algebraically closed field is rigid.

The question's reference to finite, tame and wild representation types
indicates the finite-dimensional algebra convention. In the sentence about
simple-minded collections in the bounded derived category, we use finitely
generated right modules. The ambient derived category is that of all right
modules, with boundedness and finite generation imposed on cohomology.
Hereditary means right global dimension at most one.

The simple-minded collection in that sentence is a finite family with vanishing
negative-degree morphisms, orthogonality between distinct members in degree
zero, one-dimensional endomorphism spaces, and thick generation. The
endomorphism condition is equivalent to the division-algebra condition over
the algebraically closed field since these Hom spaces are finite-dimensional.
Each member is indecomposable, so the index specifies the summand in the
question. Thick generation uses triangulated predicates closed under retracts.
In the question asking whether the summand is rigid, rigidity means vanishing
of the morphisms from the summand to its shift by one.

The universal claim includes both tame and wild types. The finite-type
assertion is given as background and is also covered by the same proposition.

Controls over the fields of orders two and three used the kernel and cokernel
of the quiver Hom differential to compute dimensions of Hom and Ext^1.
The vertex simples of the one-arrow quiver have orthogonal
Hom spaces, with diagonal dimensions one and zero self-extensions. The
Kronecker representation with arrow maps 1 and 0 has a one-dimensional
endomorphism space and a one-dimensional self-extension space. The singleton
fails thick generation because the first arrow acts invertibly on its
cohomology, a property preserved by shifts, triangles and retracts, whereas
it fails for a vertex simple.

Lemma 5.1 of Coelho Simões, Pauksztello and Ploog shows that each member is
exceptional for a finite acyclic quiver. Morita equivalence with a path
algebra gives the result for finite-dimensional hereditary algebras over
an algebraically closed field.
https://doi.org/10.1112/S0010437X21007648
-/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (Λ : Type v) [Ring Λ] [Algebra k Λ] [Module.Finite k Λ],
      IsHereditary.{u, v} Λ → ∀ {n : ℕ} (S : Fin n → ModuleDerivedCategory.{u, v} Λ),
      IsSimpleMindedCollection k Λ S → ∀ i : Fin n,
      Subsingleton (S i ⟶ (S i)⟦(1 : ℤ)⟧) := by
  sorry

end OMA.S_mo_292655
