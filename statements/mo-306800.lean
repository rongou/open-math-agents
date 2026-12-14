import Mathlib

/-!
# Measure of vectors whose exterior product is bounded

Source: https://mathoverflow.net/questions/306800
Credit: @markbentzjr

Let `x₁, ..., xₖ` be vectors in Euclidean `ℝⁿ`, and let `vₖ` be the norm of their exterior
product. The question asks for the `k`-fold Lebesgue measure of the tuples lying in the
product of the radius-`r` balls and satisfying `vₖ(x₁, ..., xₖ) < B`.

The proposition below is an exact polar-coordinate reduction of that high-dimensional
integral. After successive orthogonalization, the relevant lengths `qᵢ` range over `[0, r]`,
their product is the parallelotope volume, and the one-dimensional density of the `i`-th
orthogonal component is explicit in terms of unit-ball volumes.

## Conventions

* The canonical Euclidean space is `EuclideanSpace ℝ (Fin n)`, and a `k`-tuple of vectors is a
  function `Fin k → EuclideanSpace ℝ (Fin n)`.
* Balls are taken to be closed norm balls. The boundary has measure zero, so this does not
  affect the requested measure.
* The squared norm of `x₁ ∧ ⋯ ∧ xₖ` is encoded by the determinant of the Gram matrix
  `(⟨xᵢ, xⱼ⟩)`. Since `0 < B`, the condition on the exterior-product norm is equivalently
  written as `det Gram < B²`.
* The main statement is restricted to the nondegenerate dimensional range `1 ≤ k ≤ n`. For
  `k > n` the exterior product vanishes identically.
* `unitBallVolume 0` is the gamma-function value `1`, as required in the polar-coordinate
  weight for the first vector.
* The right-hand side is the exact iterated radial form of the integral. The theorem does not
  assert that this lower-dimensional integral has a further elementary antiderivative.
-/

namespace OMA.S_mo_306800

/-- The Lebesgue volume of the unit ball in dimension `d`. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  (Real.sqrt Real.pi) ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

/-- The Gram matrix of a finite tuple of Euclidean vectors. -/
noncomputable def gramMatrix (n k : ℕ) (x : Fin k → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => inner ℝ (x i) (x j)

/-- The measure asked about in the MathOverflow question. -/
noncomputable def boundedParallelotopeVolume (n k : ℕ) (r B : ℝ) : ℝ :=
  (MeasureTheory.volume : MeasureTheory.Measure (Fin k → EuclideanSpace ℝ (Fin n))).real
    {x | (∀ i : Fin k, ‖x i‖ ≤ r) ∧ Matrix.det (gramMatrix n k x) < B ^ 2}

/-- The radial density of the perpendicular component of the `j`-th vector, where `j` is
counted from `1`. The first factor is the area of the unit sphere in dimension `n - j + 1`,
and the last two factors are the volume of the parallel part and the spherical Jacobian. -/
noncomputable def successiveOrthogonalComponentWeight (n j : ℕ) (r q : ℝ) : ℝ :=
  ((n - j + 1 : ℕ) : ℝ) * unitBallVolume (n - j + 1) * unitBallVolume (j - 1) *
    q ^ (n - j) * Real.rpow (r ^ 2 - q ^ 2) (((j - 1 : ℕ) : ℝ) / 2)

/-- The radial form of the parallelotope-volume integral. -/
noncomputable def successiveOrthogonalIntegral (n k : ℕ) (r B : ℝ) : ℝ :=
  ∫ (q : Fin k → ℝ) in
    {q | (∀ i : Fin k, 0 ≤ q i ∧ q i ≤ r) ∧ (∏ i : Fin k, q i) < B},
    (∏ i : Fin k, successiveOrthogonalComponentWeight n (i.1 + 1) r (q i)) ∂
    (MeasureTheory.volume : MeasureTheory.Measure (Fin k → ℝ))

/-- Exact polar-coordinate evaluation of the measure of bounded vector tuples with bounded
exterior-product norm. -/
def BoundedParallelotopeMeasureEqRadialIntegral : Prop :=
  ∀ (n k : ℕ) (r B : ℝ), 0 < k → k ≤ n → 0 < r → 0 < B →
    boundedParallelotopeVolume n k r B = successiveOrthogonalIntegral n k r B

/-- Main formal statement of the question. -/
theorem main : BoundedParallelotopeMeasureEqRadialIntegral := by
  sorry

end OMA.S_mo_306800
