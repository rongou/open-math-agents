import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Matrix.Basic

namespace OMA.S_mo_248438

/-!
# Gluing connections on the projective line

We consider the standard affine open cover U1 = Spec R[t], U2 = Spec R[t^{-1}]
of P^1_R with overlap U12 = Spec R[t, t^{-1}] (formalized via LaurentPolynomial R).
Given connections nabla1 = d + A1 dt on U1 and nabla2 = d + A2 dt on U2 with
A1, A2 in M_n(R[t, t^{-1}]), we formalize:
1. The gauge action of GL_n(R[t, t^{-1}]) on connection matrices and the exact
   gluing existence condition (g . A1 = A2 <=> Dg + A2 g = g A1).
2. The isomorphism relation on glued pairs (V, nabla) via local automorphisms
   h1 in Aut_{U1}(nabla1) and h2 in Aut_{U2}(nabla2), and the canonical
   bijection between isomorphism classes of glued pairs and the double coset
   space (g0^{-1} Aut_{U2}(nabla2) g0) \ Aut_{U12}(nabla1) / Aut_{U1}(nabla1).
3. Over any field K of characteristic 0, for the trivial connections A1 = A2 = 0,
   every automorphism on U12 is constant (hence regular on both U1 and U2), so
   the set of isomorphism classes of glued pairs is a singleton.
-/

/-- Formal differentiation d/dt on Laurent polynomials R[T; T^{-1}]. -/
noncomputable def laurentDeriv {R : Type*} [CommRing R] (f : LaurentPolynomial R) :
    LaurentPolynomial R :=
  f.coeff.sum fun k c => LaurentPolynomial.C ((k : R) * c) * LaurentPolynomial.T (k - 1)

/-- Entrywise formal differentiation on matrices over R[T; T^{-1}]. -/
noncomputable def matDeriv {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial R) :=
  Matrix.of fun i j => laurentDeriv (M i j)

/-- Left gauge action of GL_n(R[T; T^{-1}]) on connection matrices A in M_n(R[T; T^{-1}]):
g . A = g A g^{-1} - (Dg) g^{-1}. -/
noncomputable def gaugeAct {R : Type*} [CommRing R] {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ)
    (A : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial R) :=
  (g : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) * A *
    ((g⁻¹ : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ) :
      Matrix (Fin n) (Fin n) (LaurentPolynomial R)) -
    matDeriv (g : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) *
      ((g⁻¹ : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ) :
        Matrix (Fin n) (Fin n) (LaurentPolynomial R))

/-- A Laurent polynomial is regular on U1 = Spec R[t] iff all negative-degree
coefficients vanish. -/
def IsRegU1 {R : Type*} [CommRing R] (f : LaurentPolynomial R) : Prop :=
  ∀ k : ℤ, k < 0 → f.coeff k = 0

/-- A Laurent polynomial is regular on U2 = Spec R[t^{-1}] iff all positive-degree
coefficients vanish. -/
def IsRegU2 {R : Type*} [CommRing R] (f : LaurentPolynomial R) : Prop :=
  ∀ k : ℤ, 0 < k → f.coeff k = 0

/-- An invertible matrix over R[T; T^{-1}] belongs to GL_n(R[t]) iff both it and
its inverse have entries regular on U1. -/
def IsRegUnitU1 {R : Type*} [CommRing R] {n : ℕ}
    (h : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ) : Prop :=
  (∀ i j, IsRegU1 ((h : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) i j)) ∧
  (∀ i j, IsRegU1 (((h⁻¹ : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial R)) i j))

/-- An invertible matrix over R[T; T^{-1}] belongs to GL_n(R[t^{-1}]) iff both it
and its inverse have entries regular on U2. -/
def IsRegUnitU2 {R : Type*} [CommRing R] {n : ℕ}
    (h : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ) : Prop :=
  (∀ i j, IsRegU2 ((h : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) i j)) ∧
  (∀ i j, IsRegU2 (((h⁻¹ : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ) :
    Matrix (Fin n) (Fin n) (LaurentPolynomial R)) i j))

/-- A gluing datum for a vector bundle with connection on P^1 restricting to
(O_{U1}^n, d + A1 dt) and (O_{U2}^n, d + A2 dt). -/
abbrev Gluing {R : Type*} [CommRing R] {n : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) :=
  { g : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ // gaugeAct g A₁ = A₂ }

/-- Automorphisms of (O_{U12}^n, d + A1 dt) on the overlap U12 = Spec R[t, t^{-1}]. -/
abbrev Aut12 {R : Type*} [CommRing R] {n : ℕ}
    (A₁ : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) :=
  { γ : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ // gaugeAct γ A₁ = A₁ }

/-- Two gluing data define isomorphic pairs (V, nabla) on P^1 iff they differ by
local bundle-with-connection automorphisms h1 on U1 and h2 on U2. -/
def GluingIso {R : Type*} [CommRing R] {n : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial R))
    (g g' : Gluing A₁ A₂) : Prop :=
  ∃ (h₁ h₂ : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ),
    IsRegUnitU1 h₁ ∧ gaugeAct h₁ A₁ = A₁ ∧
    IsRegUnitU2 h₂ ∧ gaugeAct h₂ A₂ = A₂ ∧
    g'.1 = h₂ * g.1 * h₁⁻¹

/-- Double coset equivalence relation on Aut_{U12}(nabla1) by
(g0^{-1} Aut_{U2}(nabla2) g0) on the left and Aut_{U1}(nabla1) on the right. -/
def DoubleCosetRel {R : Type*} [CommRing R] {n : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial R))
    (g₀ : Gluing A₁ A₂) (γ γ' : Aut12 A₁) : Prop :=
  ∃ (h₁ h₂ : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ),
    IsRegUnitU1 h₁ ∧ gaugeAct h₁ A₁ = A₁ ∧
    IsRegUnitU2 h₂ ∧ gaugeAct h₂ A₂ = A₂ ∧
    γ'.1 = (g₀.1⁻¹ * h₂ * g₀.1) * γ.1 * h₁⁻¹

/-- Main theorem for mo-248438:
1. Gauge action axioms and differential equation characterization of gluings.
2. Equivalence relation properties and canonical bijection between isomorphism
   classes of glued pairs (V, nabla) and the double coset space
   (g0^{-1} Aut_{U2}(nabla2) g0) \ Aut_{U12}(nabla1) / Aut_{U1}(nabla1).
3. Over any characteristic-0 field K, for A1 = A2 = 0 every automorphism on U12
   is constant (regular on U1 and U2) and the glued pair is unique up to isomorphism. -/
theorem main :
    (∀ {R : Type} [CommRing R] {n : ℕ}
      (A₁ A₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial R))
      (g g₁ g₂ : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ),
      gaugeAct (1 : (Matrix (Fin n) (Fin n) (LaurentPolynomial R))ˣ) A₁ = A₁ ∧
      gaugeAct (g₁ * g₂) A₁ = gaugeAct g₁ (gaugeAct g₂ A₁) ∧
      (gaugeAct g A₁ = A₂ ↔
        matDeriv (g : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) +
          A₂ * (g : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) =
          (g : Matrix (Fin n) (Fin n) (LaurentPolynomial R)) * A₁)) ∧
    (∀ {R : Type} [CommRing R] {n : ℕ}
      (A₁ A₂ : Matrix (Fin n) (Fin n) (LaurentPolynomial R))
      (g₀ : Gluing A₁ A₂),
      Equivalence (GluingIso A₁ A₂) ∧
      Equivalence (DoubleCosetRel A₁ A₂ g₀) ∧
      Nonempty (Quot (GluingIso A₁ A₂) ≃ Quot (DoubleCosetRel A₁ A₂ g₀))) ∧
    (∀ {K : Type} [Field K] [CharZero K] (n : ℕ),
      (∀ γ : Aut12 (0 : Matrix (Fin n) (Fin n) (LaurentPolynomial K)),
        (∀ i j (k : ℤ), k ≠ 0 →
          ((γ.1 : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) i j).coeff k = 0) ∧
        IsRegUnitU1 γ.1 ∧ IsRegUnitU2 γ.1) ∧
      Nonempty (Quot (GluingIso (0 : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) 0)) ∧
      Subsingleton (Quot (GluingIso (0 : Matrix (Fin n) (Fin n) (LaurentPolynomial K)) 0))) := by
  sorry

end OMA.S_mo_248438
