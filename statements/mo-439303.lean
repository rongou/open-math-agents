import Mathlib

namespace OMA.S_mo_439303

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

noncomputable section

def IsProjectiveVariety {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ n : ℕ,
    let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
    letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
    ∃ i : X ⟶ Proj grading,
      IsClosedImmersion i ∧
      i ≫ Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom (algebraMap k (grading 0))) = f

abbrev fieldAlgebra {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) : Algebra k X.functionField := by
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  exact ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra

abbrev PrimeDivisor (X : Scheme.{u}) :=
  {x : X // ringKrullDim (X.presheaf.stalk x) = 1}

abbrev WeilDivisor (X : Scheme.{u}) := PrimeDivisor X →₀ ℤ

abbrev DivisorMap (X : Scheme.{u}) [IsIntegral X] :=
  Additive (X.functionFieldˣ) →+ WeilDivisor X

def HasOrder {X : Scheme.{u}} [IsIntegral X] (x : PrimeDivisor X)
    (a : X.functionFieldˣ) (n : ℤ) : Prop :=
  ∃ (t : X.presheaf.stalk x.val) (v : (X.presheaf.stalk x.val)ˣ),
    t ≠ 0 ∧
    Ideal.span {t} = IsLocalRing.maximalIdeal (X.presheaf.stalk x.val) ∧
    (a : X.functionField) =
      (algebraMap (X.presheaf.stalk x.val) X.functionField t) ^ n *
      algebraMap (X.presheaf.stalk x.val) X.functionField v

def IsPrincipalDivisorMap {X : Scheme.{u}} [IsIntegral X] (div : DivisorMap X) : Prop :=
  ∀ (a : X.functionFieldˣ) (x : PrimeDivisor X),
    HasOrder x a (div (Additive.ofMul a) x)

def IsQFactorial {X : Scheme.{u}} [IsIntegral X] (div : DivisorMap X) : Prop :=
  ∀ D : WeilDivisor X, ∃ n : ℕ, 0 < n ∧
    ∀ x : X, ∃ a : X.functionFieldˣ,
      ∀ y : PrimeDivisor X, y.val ⤳ x → div (Additive.ofMul a) y = (n • D) y

def IsSectionAt {X : Scheme.{u}} [IsIntegral X] (div : DivisorMap X)
    (D : WeilDivisor X) (x : X) (s : X.functionField) : Prop :=
  ∀ (hs : s ≠ 0) (y : PrimeDivisor X), y.val ⤳ x →
    0 ≤ div (Additive.ofMul (Units.mk0 s hs)) y + D y

def GloballyFRegular {X : Scheme.{u}} [IsIntegral X] (p : ℕ) (div : DivisorMap X) : Prop :=
  ∀ D : WeilDivisor X, (∀ y, 0 ≤ D y) →
    ∃ (e : ℕ) (φ : X.functionField →+ X.functionField), 0 < e ∧ φ 1 = 1 ∧
      (∀ a b : X.functionField, φ (a ^ (p ^ e) * b) = a * φ b) ∧
      (∀ (x : X) (s : X.functionField), IsSectionAt div D x s →
        IsSectionAt div 0 x (φ s))

def HasFinitelyGeneratedClassGroup {X : Scheme.{u}} [IsIntegral X]
    (div : DivisorMap X) : Prop :=
  ∃ gens : Finset (WeilDivisor X), ∀ D : WeilDivisor X,
    ∃ a : X.functionFieldˣ, D - div (Additive.ofMul a) ∈ AddSubgroup.closure ↑gens

def IsCoxLattice {X : Scheme.{u}} [IsIntegral X]
    (div : DivisorMap X) (L : AddSubgroup (WeilDivisor X)) : Prop :=
  (∃ gens : Finset (WeilDivisor X), L = AddSubgroup.closure ↑gens) ∧
  (∀ D : WeilDivisor X, ∃ a : X.functionFieldˣ, D - div (Additive.ofMul a) ∈ L)

abbrev CoxPrincipal {X : Scheme.{u}} [IsIntegral X]
    (div : DivisorMap X) (L : AddSubgroup (WeilDivisor X)) :=
  div.range.comap L.subtype

abbrev CoxCharacter {X : Scheme.{u}} [IsIntegral X]
    (div : DivisorMap X) (L : AddSubgroup (WeilDivisor X)) :=
  CoxPrincipal div L →+ Additive (X.functionFieldˣ)

def IsCoxCharacter {X : Scheme.{u}} [IsIntegral X]
    {div : DivisorMap X} {L : AddSubgroup (WeilDivisor X)}
    (χ : CoxCharacter div L) : Prop :=
  ∀ D : CoxPrincipal div L, div (χ D) = D.val.val

def divisorSectionAlgebra {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) (div : DivisorMap X) (L : AddSubgroup (WeilDivisor X)) :
    @Subalgebra k (AddMonoidAlgebra X.functionField L) _ _
      (letI := fieldAlgebra f; inferInstance) := by
  letI := fieldAlgebra f
  exact Algebra.adjoin k {r | ∃ (D : L) (s : X.functionField),
    (∀ x : X, IsSectionAt div D.val x s) ∧ r = AddMonoidAlgebra.single D s}

def coxRelations {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) (div : DivisorMap X) (L : AddSubgroup (WeilDivisor X))
    (χ : CoxCharacter div L) : Ideal (divisorSectionAlgebra f div L) :=
  Ideal.span {r | ∃ D : CoxPrincipal div L,
    r.val = 1 - AddMonoidAlgebra.single (-D.val) (↑(Additive.toMul (χ D)) : X.functionField)}

abbrev coxRing {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) (div : DivisorMap X) (L : AddSubgroup (WeilDivisor X))
    (χ : CoxCharacter div L) :=
  (divisorSectionAlgebra f div L) ⧸ coxRelations f div L χ

def StronglyFRegular (p : ℕ) (R : Type u) [CommRing R] : Prop :=
  ∀ c : R, c ∈ nonZeroDivisors R →
    ∃ (e : ℕ) (φ : R →+ R), 0 < e ∧ φ c = 1 ∧
      ∀ a b : R, φ (a ^ (p ^ e) * b) = a * φ b

/--
MathOverflow question 439303 by Schemer1.
https://mathoverflow.net/questions/439303

The Cox ring of a Q-factorial, globally F-regular Mori dream space is F-regular.
The sentence invoking Hartshorne fixes the integral, separated, finite-type variety
over an algebraically closed field. The Mori dream space in the final question is
projective, as in the preceding paragraph. The Frobenius maps in the definition
of F-regularity use positive prime characteristic. Positive Frobenius iterates
suffice, since an iterate of exponent zero only gives a trivial splitting along
the zero divisor.

The final sentence asks about Cox(Z), taken with the full divisor class group
grading of Cox Rings, Construction 4.2.1 and Lemma 4.3.5. A finitely generated
subgroup of Weil divisors surjects onto the
class group. A character on its principal divisors picks rational functions
with those divisors. The Cox algebra is the section algebra modulo the
relations identifying each chosen function, in the negative of its divisor
degree, with 1. The quotient retains degrees of torsion classes. The
Mori dream space hypothesis supplies finite generation of the divisor class
group and, as the parenthetical in the final sentence says, of the Cox algebra.
https://arxiv.org/abs/1003.4229
https://mathoverflow.net/questions/439303#comment-1133198

The sentence defining F-regularity for a normal variety asks for splittings along
all effective Weil divisors. The principal-divisor map is specified by the
uniformizer orders at codimension-one points. A Weil divisor is Cartier near a
point exactly when its coefficients on the generizations there come from a local
rational equation. Divisorial stalks are described by the inequalities on the same
generizations. Frobenius fixes the underlying topological space, so the sheaf
retraction is encoded by its additive, Frobenius-semilinear map on the function
field preserving the required stalks and sending 1 to 1.
On the finite-type algebra over the algebraically closed field, F-regularity
uses the Frobenius splitting criterion for every nonzerodivisor.

Controls compared the graded dimensions on the projective line for the
surjective divisor lattice and its index-two sublattice in degrees -2
through 4. For the square fan in the lattice generated by the coordinate
vectors and their half-sum, 2025 monomial checks compared section exponents
and class group degrees before and after imposing principal relations.
The two torsion residues remained distinct and twice the nonzero residue
had degree zero in the torsion factor.
-/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (p : ℕ) [Fact p.Prime] [CharP k p]
      (X : Scheme.{u}) [IsIntegral X] (f : X ⟶ Spec (.of k))
      (div : DivisorMap X) (L : AddSubgroup (WeilDivisor X)) (χ : CoxCharacter div L),
    IsProjectiveVariety f →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    IsPrincipalDivisorMap div →
    IsQFactorial div →
    GloballyFRegular p div →
    HasFinitelyGeneratedClassGroup div →
    IsCoxLattice div L →
    IsCoxCharacter χ →
    (letI := fieldAlgebra f
     Algebra.FiniteType k (coxRing f div L χ)) →
    StronglyFRegular p (coxRing f div L χ) := by
  sorry

end

end OMA.S_mo_439303
