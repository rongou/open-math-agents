import Mathlib

/-!
# Harmonic polynomials for a finite complex linear group

Seppo asks for a basis of the polynomials annihilated by the invariant
constant-coefficient differential operators of positive order and zero
constant term. For any finite linear group the theorem gives a finite
coefficient matrix and a second basis formula using the coinvariant algebra.
It also treats the literal convention allowing the identity operator.

In coordinates a linear action on differential symbols fixes complex
constants and takes each coordinate to a homogeneous form of degree one.
The orbit cardinality of each coordinate bounds its possible exponent.
In the quotient, select an independent spanning subfamily of the bounded
monomials. The coefficient of exponent u in the harmonic polynomial
indexed by basis vector i is the i-th coordinate of the class of the
monomial with exponent u, divided by the product of the u_j factorials.

For simultaneous negation on the complex plane, the harmonics are exactly
the span of 1, x, and y. Derivatives of any single harmonic miss some
element of this space.

Question by Seppo, MathOverflow 224985 (2015)
https://mathoverflow.net/questions/224985/
-/

noncomputable section
namespace OMA.S_mo_224985

section
open Polynomial
open scoped Polynomial

variable {G R K : Type*} [Group G] [Fintype G] [CommRing R] [CommRing K]

variable [MulSemiringAction G R]

def hilbertIdeal (G : Type*) [Group G] [MulSemiringAction G R] (aug : R →+* K) : Ideal R :=
  Ideal.span {q | (∀ g : G, g • q = q) ∧ aug q = 0}

end

section
open MvPolynomial Finset
open scoped BigOperators

abbrev Ex (n : ℕ) := Fin n →₀ ℕ

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

def weight {n : ℕ} (u : Ex n) : ℂ := ∏ i, (u i).factorial

def pair {n : ℕ} (p : Poly n) : Poly n →ₗ[ℂ] ℂ :=
  (basisMonomials (Fin n) ℂ).constr ℂ (fun u => weight u * coeff u p)

end

section
open MvPolynomial

def differential {n : ℕ} (q p : Poly n) : Poly n := by
  classical exact if h : ∃ y : Poly n, ∀ r, pair y r = pair p (r*q) then h.choose else 0

def positiveInvariants {n : ℕ} (G : Type*) [Group G] [MulSemiringAction G (Poly n)] :
    Set (Poly n) := {q | (∀ g : G, g • q = q) ∧ constantCoeff q = 0}

def Harmonic {n : ℕ} (G : Type*) [Group G] [MulSemiringAction G (Poly n)] (p : Poly n) :=
  ∀ q ∈ positiveInvariants (n:=n) G, differential q p = 0

end

section
open MvPolynomial Finset Module

def exponents {n : ℕ} (d : Fin n → ℕ) : Finset (Ex n) := by
  classical
  exact Finset.univ.image (fun u : ∀ i, Fin (d i) =>
    (Finsupp.equivFunOnFinite.symm (fun i => (u i).val) : Ex n))

end

section
open MvPolynomial Module

def monomialClasses {n : ℕ} (I : Ideal (Poly n)) (d : Fin n → ℕ) : Finset (Poly n ⧸ I) := by
  classical exact (exponents d).image (fun u => Ideal.Quotient.mk I (monomial u 1))

end

section
open MvPolynomial

def flip (n : ℕ) : Poly n →ₐ[ℂ] Poly n := aeval (fun i => -(X i : Poly n))

def firstOrder (a b c : ℂ) : Poly 2 := C a + C b * X 0 + C c * X 1

def signHarmonic (p : Poly 2) := ∀ q : Poly 2, flip 2 q = q → constantCoeff q = 0 → differential q p = 0

end

section
open MvPolynomial Finset

def orbitSize {n : ℕ} (G : Type*) [Group G] [MulSemiringAction G (Poly n)] (i : Fin n) : ℕ :=
  Nat.card (G ⧸ MulAction.stabilizer G (X i : Poly n))

def orbitSum {n : ℕ} (G : Type*) [Group G] [Fintype G] [MulSemiringAction G (Poly n)] (q : Poly n) : Poly n :=
  ∑ g : G, g • q

def generators {n : ℕ} (G : Type*) [Group G] [Fintype G] [MulSemiringAction G (Poly n)] : Finset (Poly n) := by
  classical
  let d := orbitSize (n:=n) G
  let U := (exponents (fun _ : Fin n => (∑ i, d i)+1)).erase 0
  exact (Finset.univ.image (fun i => (X i : Poly n)^(d i))) ∪
    (U.image (fun u => orbitSum G (monomial u (1:ℂ))))

variable {n : ℕ} {G : Type*} [Group G] [Fintype G] [MulSemiringAction G (Poly n)]

end

section
open MvPolynomial Module

def fromBasis {n : ℕ} (I : Ideal (Poly n)) (d : Fin n → ℕ)
    {κ : Type*} (b : Basis κ ℂ (Poly n ⧸ I)) (i : κ) : Poly n :=
  ∑ u ∈ exponents d, monomial u (b.repr (Ideal.Quotient.mk I (monomial u 1)) i / weight u)

end

open MvPolynomial Module

theorem main :
    (∀ (n : ℕ) (G : Type) [Group G] [Fintype G] [MulSemiringAction G (Poly n)],
      (∀ (g : G) (c : ℂ), g • (C c : Poly n) = C c) →
      (∀ (g : G) (i : Fin n), IsHomogeneous (g • (X i : Poly n)) 1) →
      let I := hilbertIdeal G (constantCoeff (σ:=Fin n) (R:=ℂ))
      let d := orbitSize (n:=n) G
      Ideal.span (generators (n:=n) G : Set (Poly n)) = I ∧
      (∀ i, (X i : Poly n)^d i ∈ I) ∧
      (∀ p : Poly n, Harmonic G p ↔
        p.support ⊆ exponents d ∧
        ∀ q ∈ generators (n:=n) G, ∀ u ∈ exponents d,
          ∑ v ∈ q.support, coeff v q * (weight (u+v) * coeff (u+v) p) = 0) ∧
      (∃ s : Finset (Poly n ⧸ I), s ⊆ monomialClasses I d ∧
        ∃ b : Basis s ℂ (Poly n ⧸ I), (∀ i : s, b i = i.val) ∧
          LinearIndependent ℂ (fromBasis I d b) ∧
          (∀ p : Poly n, p ∈ Submodule.span ℂ (Set.range (fromBasis I d b)) ↔ Harmonic G p)) ∧
      (∀ p : Poly n, (∀ q : Poly n, (∀ g : G, g • q = q) → differential q p = 0) → p = 0)) ∧
    (∀ (n : ℕ) (p : Poly n) (i : Fin n), differential (X i) p = pderiv i p) ∧
    (∀ (n : ℕ) (p q r : Poly n) (c : ℂ), differential (C c) p = c • p ∧
      differential (q+r) p = differential q p + differential r p ∧
      differential (q*r) p = differential q (differential r p)) ∧
    (∀ p : Poly 2, flip 2 (flip 2 p) = p ∧
      (signHarmonic p ↔ ∃ a b c, p = firstOrder a b c) ∧
      (signHarmonic p → ∃ h : Poly 2, signHarmonic h ∧
        h ∉ Submodule.span ℂ (Set.range (fun q : Poly 2 => differential q p)))) := by
  sorry

end OMA.S_mo_224985
