import Mathlib

namespace OMA.S_mo_189282

open MvPolynomial

-- Squared Euclidean distance between two points in R^3.
def sqDist (x y : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (y i - x i) ^ 2

-- Real algebraic zero locus V(f) subset R^3 of a trivariate real polynomial.
noncomputable def zeroSet (f : MvPolynomial (Fin 3) ℝ) : Set (Fin 3 → ℝ) :=
  {y | MvPolynomial.aeval y f = 0}

-- Algebraic gradient of a trivariate real polynomial at y in R^3.
noncomputable def polyGrad (f : MvPolynomial (Fin 3) ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => MvPolynomial.aeval y (MvPolynomial.pderiv i f)

-- Defining polynomial of the unit sphere S^2 in R^3.
noncomputable def spherePoly : MvPolynomial (Fin 3) ℝ :=
  X (0 : Fin 3) ^ 2 + X 1 ^ 2 + X 2 ^ 2 - 1

-- Defining polynomial of an axis-aligned ellipsoid sum a_i y_i^2 = 1 in R^3.
noncomputable def ellipsoidPoly (a : Fin 3 → ℝ) : MvPolynomial (Fin 3) ℝ :=
  (∑ i : Fin 3, C (a i) * X i ^ 2) - 1

-- Univariate degree-6 secular polynomial governing the Euclidean distance
-- critical points on the ellipsoid sum a_i y_i^2 = 1 from a query point x.
noncomputable def secularPoly (a x : Fin 3 → ℝ) : Polynomial ℝ :=
  (∑ i : Fin 3,
      Polynomial.C (a i * x i ^ 2) *
        ∏ j ∈ Finset.univ.erase i, (1 - Polynomial.C (2 * a j) * Polynomial.X) ^ 2) -
    ∏ j : Fin 3, (1 - Polynomial.C (2 * a j) * Polynomial.X) ^ 2

-- Main theorem on finding the nearest point on a compact real algebraic set in R^3:
-- (1) Existence and positive distance of a global nearest point on any nonempty
--     compact real algebraic set V(f) from any external point x not in V(f).
-- (2) First-order algebraic Euclidean distance (Lagrange multiplier) equation
--     at every smooth local nearest point of V(f).
-- (3) Exact ED critical locus of cardinality 2 (EDdegree = 2) and unique global
--     nearest point on S^2 for every x != 0, versus focal degeneracy at x = 0.
-- (4) Exact reduction of 3D nearest-point search on any ellipsoid sum a_i y_i^2 = 1
--     (a_i > 0) to root-finding of the degree-6 univariate secular polynomial.
theorem main :
    (∀ (f : MvPolynomial (Fin 3) ℝ),
      (zeroSet f).Nonempty → IsCompact (zeroSet f) →
      ∀ x : Fin 3 → ℝ, x ∉ zeroSet f →
        ∃ y₀ ∈ zeroSet f,
          (∀ y ∈ zeroSet f, sqDist x y₀ ≤ sqDist x y) ∧ 0 < sqDist x y₀) ∧
    (∀ (f : MvPolynomial (Fin 3) ℝ) (x y₀ : Fin 3 → ℝ),
      y₀ ∈ zeroSet f →
      IsLocalMinOn (sqDist x) (zeroSet f) y₀ →
      polyGrad f y₀ ≠ 0 →
      ∃ lam : ℝ, ∀ i : Fin 3, y₀ i - x i = lam * polyGrad f y₀ i) ∧
    (IsCompact (zeroSet spherePoly) ∧
      (zeroSet spherePoly).Nonempty ∧
      (∀ x : Fin 3 → ℝ, x ≠ 0 →
        let r : ℝ := Real.sqrt (sqDist 0 x)
        let yPos : Fin 3 → ℝ := fun i => x i / r
        let yNeg : Fin 3 → ℝ := fun i => -x i / r
        yPos ≠ yNeg ∧
        {y ∈ zeroSet spherePoly |
          ∃ lam : ℝ, ∀ i : Fin 3, y i - x i = lam * polyGrad spherePoly y i} = {yPos, yNeg} ∧
        (∀ y ∈ zeroSet spherePoly, sqDist x yPos ≤ sqDist x y ∧ sqDist x y ≤ sqDist x yNeg) ∧
        (∀ y ∈ zeroSet spherePoly, sqDist x y = sqDist x yPos → y = yPos)) ∧
      (∀ y ∈ zeroSet spherePoly, sqDist 0 y = 1)) ∧
    (∀ (a x : Fin 3 → ℝ), (∀ i, 0 < a i) →
      (secularPoly a x).natDegree = 6 ∧
      (∀ y ∈ zeroSet (ellipsoidPoly a), ∀ lam : ℝ,
        (∀ i : Fin 3, y i - x i = lam * polyGrad (ellipsoidPoly a) y i) →
        (secularPoly a x).eval lam = 0 ∧
        ((∀ i, x i ≠ 0) →
          ∀ i : Fin 3, 1 - 2 * lam * a i ≠ 0 ∧ y i = x i / (1 - 2 * lam * a i)))) := by
  sorry

end OMA.S_mo_189282
