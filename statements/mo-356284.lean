import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace OMA.S_mo_356284

open Polynomial Matrix

/-!
# Explicit Algebraic Dependence via Elimination Theory (MO-356284)

Given a dominant regular map `f : V → W` with `dim V = n > m = dim W`, a transcendence basis
`v₁, …, v_{n-m}` of `k(V)` over `k(W)`, and defining polynomial equations for `V` and `f`,
each remaining coordinate `vᵢ` satisfies a nonzero polynomial relation
`Fᵢ(vᵢ; v₁, …, v_{n-m}; w₁, …, w_M) = 0`.

This formalization establishes the three explicit algebraic constructions of `Fᵢ`:
1. **Multiplication-operator characteristic polynomial (Cayley–Hamilton)**: when the quotient
   algebra has an explicit finite `K`-spanning family `e₁, …, e_d` (e.g. normal forms modulo a
   Gröbner basis) and multiplication by `v` has action matrix `M`, the monic polynomial
   `M.charpoly ∈ K[X]` explicitly annihilates `v`.
2. **Sylvester resultant elimination**: the determinant of the `(m + n) × (m + n)` Sylvester
   matrix of `P, Q ∈ R[Y]` lies explicitly in the elimination ideal `(P, Q) ∩ R` via Bézout
   cofactors `A · P + B · Q = C (sylvesterResultant m n P Q)`, hence vanishes on every common
   zero of `P` and `Q`.
3. **Explicit denominator clearing**: multiplying a fraction-coefficient dependence relation
   over `K = Frac(D)` by the product of denominators produces an explicit nonzero polynomial
   in `D[X]` annihilating `v`.
4. **Worked morphism witness**: for the hypersurface `V : v₃² + v₁ v₃ + v₂ = 0` and regular
   map `w = v₃² - v₂`, the `4 × 4` Sylvester resultant eliminating `v₃` explicitly yields
   `4 v₂² + (4 w - v₁²) v₂ + (w² - v₁² w) = 0`.
-/

/-- The `(m + n) × (m + n)` Sylvester matrix of `P, Q ∈ R[X]` (in ascending-power order),
whose first `n` rows encode `X^r · P(X)` (`0 ≤ r < n`) and whose last `m` rows encode
`X^s · Q(X)` (`0 ≤ s < m`). -/
def sylvesterMatrix {R : Type*} [CommRing R] (m n : Nat) (P Q : Polynomial R) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  fun r j =>
    if r.1 < n then
      if r.1 ≤ j.1 then P.coeff (j.1 - r.1) else 0
    else
      if r.1 - n ≤ j.1 then Q.coeff (j.1 - (r.1 - n)) else 0

/-- The Sylvester resultant of `P, Q ∈ R[X]` with respect to formal degree bounds `m, n`. -/
def sylvesterResultant {R : Type*} [CommRing R] (m n : Nat) (P Q : Polynomial R) : R :=
  (sylvesterMatrix m n P Q).det

/-- Clearing denominators in a degree-`d` polynomial with rational coefficients `a j / b j`
produces an explicit polynomial in `D[X]` whose `j`-th coefficient is `a j * ∏_{l ≠ j} b l`. -/
noncomputable def clearDenomPoly {D : Type*} [CommRing D] (d : Nat) (a b : Fin (d + 1) → D) : Polynomial D :=
  ∑ j : Fin (d + 1), C (a j * ∏ l ∈ Finset.univ.erase j, b l) * X ^ j.1

theorem main :
    -- (1) Explicit annihilating polynomial via Cayley–Hamilton on a finite spanning family
    (∀ (K A : Type) [CommRing K] [CommRing A] [Algebra K A]
        (d : Nat) (e : Fin d → A) (c : Fin d → K)
        (v : A) (M : Matrix (Fin d) (Fin d) K),
        (∑ i : Fin d, c i • e i = 1) →
        (∀ j : Fin d, v * e j = ∑ i : Fin d, M i j • e i) →
        M.charpoly.Monic ∧ Polynomial.aeval v M.charpoly = 0) ∧
    -- (2) Explicit Sylvester resultant Bézout elimination identity & vanishing on common roots
    (∀ (R : Type) [CommRing R] (m n : Nat) (_ : 0 < m + n) (P Q : Polynomial R),
        P.natDegree ≤ m → Q.natDegree ≤ n →
        (∃ A B : Polynomial R, A * P + B * Q = C (sylvesterResultant m n P Q)) ∧
        (∀ (S : Type) [CommRing S] (φ : R →+* S) (y : S),
          P.eval₂ φ y = 0 → Q.eval₂ φ y = 0 → φ (sylvesterResultant m n P Q) = 0)) ∧
    -- (3) Explicit denominator clearing preserves algebraic dependence and non-vanishing
    (∀ (D E : Type) [CommRing D] [CommRing E] (ι : D →+* E)
        (d : Nat) (a b : Fin (d + 1) → D) (binv : Fin (d + 1) → E),
        (∀ j : Fin (d + 1), ι (b j) * binv j = 1) →
        (∀ v : E,
          (clearDenomPoly d a b).eval₂ ι v =
            ι (∏ l : Fin (d + 1), b l) *
              ∑ j : Fin (d + 1), ι (a j) * binv j * v ^ j.1) ∧
        (∀ v : E,
          (∑ j : Fin (d + 1), ι (a j) * binv j * v ^ j.1 = 0) →
          (clearDenomPoly d a b).eval₂ ι v = 0)) ∧
    (∀ (D : Type) [CommRing D] [IsDomain D] (d : Nat) (a b : Fin (d + 1) → D),
        (∀ l : Fin (d + 1), b l ≠ 0) →
        (∃ k : Fin (d + 1), a k ≠ 0) →
        clearDenomPoly d a b ≠ 0) ∧
    -- (4) Concrete 4×4 Sylvester resultant elimination witness for V : v₃² + v₁ v₃ + v₂ = 0,
    --     f(v₁, v₂, v₃) = v₃² - v₂ = w
    (∀ (R : Type) [CommRing R] (v₁ v₂ w : R),
        sylvesterResultant 2 2
          (X ^ 2 + C v₁ * X + C v₂)
          (X ^ 2 - C (v₂ + w)) =
          4 * v₂ ^ 2 + (4 * w - v₁ ^ 2) * v₂ + (w ^ 2 - v₁ ^ 2 * w)) ∧
    (∀ (R : Type) [CommRing R] (v₁ v₂ v₃ w : R),
        v₃ ^ 2 + v₁ * v₃ + v₂ = 0 →
        v₃ ^ 2 - v₂ = w →
        4 * v₂ ^ 2 + (4 * w - v₁ ^ 2) * v₂ + (w ^ 2 - v₁ ^ 2 * w) = 0) := by
  sorry

end OMA.S_mo_356284
