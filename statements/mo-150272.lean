import Mathlib

/-!
# Is every integral simple fusion ring categorifiable?

https://mathoverflow.net/questions/150272
Asked by Sebastien Palcoux.

Every integral simple fusion ring is the Grothendieck ring of a fusion category,
with its distinguished basis corresponding to the simple isomorphism classes.

The question refers to the basic elements of a fusion ring. The finite index type
labels those elements, and the natural-number structure constants specify the
multiplication of their free abelian group. The axioms encode the unit,
associativity, and the based-ring involution and unit coefficient.

The question defines integrality by integer Perron–Frobenius dimensions.
The positive integer dimension character encodes this condition. Its vector of
values is a strictly positive eigenvector for the transpose of each left
multiplication matrix, so the corresponding eigenvalue is its spectral radius.

The question defines simplicity by the absence of a non-trivial fusion subring.
A subset containing the unit and closed under duals and all product constituents
must consist of just the unit or be the entire basis.

The question defines categorifiability by the Grothendieck ring of a fusion
category and refers to Etingof, Nikshych and Ostrik for fusion categories.
We use complex-linear semisimple rigid monoidal categories with simple unit,
the usual complex characteristic-zero case of that reference. The finite
biproduct decompositions express semisimplicity and the tensor multiplicities
recover the based Grothendieck ring. Such a category admits a small model by
taking a skeleton of the finite sums of its simple representatives.

Numerical controls used the trivial and order-two group rings and the rank-eight
ring F660 from https://arxiv.org/abs/2203.06522, Section 7.2. For each table,
the unit, duality, associativity, and dimension equations held, and enumeration
found exactly the unit and whole basis as closed subsets, coinciding at rank one.
For F660 the squared dimensions summed to 660 and the three sums in the
pentagon obstruction agreed with the published values 0, 1, and 1.
-/

namespace OMA.S_mo_150272

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators MonoidalCategory

structure FusionRules (I : Type) [Fintype I] [DecidableEq I] where
  unit : I
  dual : I → I
  mult : I → I → I → ℕ
  dual_involutive : Function.Involutive dual
  unit_mul : ∀ i k, mult unit i k = if i = k then 1 else 0
  mul_unit : ∀ i k, mult i unit k = if i = k then 1 else 0
  mul_assoc : ∀ i j k l,
    (∑ s, mult i j s * mult s k l) = ∑ s, mult j k s * mult i s l
  dual_mul : ∀ i j k, mult (dual j) (dual i) (dual k) = mult i j k
  unit_coeff : ∀ i j, mult i j unit = if dual i = j then 1 else 0

def Integral {I : Type} [Fintype I] [DecidableEq I] (R : FusionRules I) : Prop :=
  ∃ d : I → ℕ, d R.unit = 1 ∧ (∀ i, 0 < d i) ∧
    ∀ i j, (∑ k, R.mult i j k * d k) = d i * d j

def IsSimple {I : Type} [Fintype I] [DecidableEq I] (R : FusionRules I) : Prop :=
  ∀ S : Set I, R.unit ∈ S →
    (∀ i ∈ S, R.dual i ∈ S) →
    (∀ i ∈ S, ∀ j ∈ S, ∀ k, 0 < R.mult i j k → k ∈ S) →
    S = {R.unit} ∨ S = Set.univ

def Categorifiable {I : Type} [Fintype I] [DecidableEq I] (R : FusionRules I) : Prop :=
  ∃ (C : Type) (cat : Category.{0} C),
    letI := cat
    ∃ (ab : Abelian C) (mon : MonoidalCategory C),
      letI := ab
      letI := mon
      letI : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
      ∃ (lin : Linear ℂ C) (additiveTensor : MonoidalPreadditive C),
        letI := lin
        letI := additiveTensor
        Nonempty (MonoidalLinear ℂ C) ∧ Nonempty (RigidCategory C) ∧
        (∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) ∧
        ∃ X : I → C,
          (∀ i, Simple (X i)) ∧
          (∀ i j, Nonempty (X i ≅ X j) → i = j) ∧
          Nonempty (X R.unit ≅ 𝟙_ C) ∧
          (∀ Y : C, ∃ m : I → ℕ,
            Nonempty (Y ≅ biproduct (fun s : Sigma (fun i : I => Fin (m i)) => X s.1))) ∧
          ∀ i j, Nonempty (X i ⊗ X j ≅
            biproduct (fun s : Sigma (fun k : I => Fin (R.mult i j k)) => X s.1))

theorem main : ∀ (I : Type) [Fintype I] [DecidableEq I] (R : FusionRules I),
    Integral R → IsSimple R → Categorifiable R := by
  sorry

end OMA.S_mo_150272
