import Mathlib

namespace OMA.S_mo_338538

universe u v

/-- Point-on-side comparison for a nonpositive lower curvature bound.
The zero-curvature inequality is the Euclidean squared-distance formula.
For negative curvature the inequality is the hyperbolic interpolation formula,
with `√(-κ)` converting distances to the curvature minus one model. -/
def LowerCurvatureComparison (X : Type u) [MetricSpace X] (κ : ℝ) : Prop :=
  ∀ (p x y z : X) (t : ℝ), 0 ≤ t → t ≤ 1 →
    dist x z = t * dist x y → dist z y = (1 - t) * dist x y →
    if κ = 0 then
      (1 - t) * dist p x ^ 2 + t * dist p y ^ 2 - t * (1 - t) * dist x y ^ 2
        ≤ dist p z ^ 2
    else
      let s := Real.sqrt (-κ)
      Real.sinh (s * ((1 - t) * dist x y)) * Real.cosh (s * dist p x) +
        Real.sinh (s * (t * dist x y)) * Real.cosh (s * dist p y)
        ≤ Real.sinh (s * dist x y) * Real.cosh (s * dist p z)

/-- A complete, locally compact geodesic metric space with curvature bounded
below and Hausdorff dimension `n`. -/
def IsAlexandrov (X : Type u) [MetricSpace X] (n : ℕ) : Prop :=
  CompleteSpace X ∧ LocallyCompactSpace X ∧
    (∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s - t| * dist x y) ∧
    (∃ κ : ℝ, κ ≤ 0 ∧ LowerCurvatureComparison X κ) ∧
    dimH (Set.univ : Set X) = n

/-- Pointed Gromov–Hausdorff convergence in the relation formulation for
proper geodesic spaces. Both projections cover the prescribed closed balls,
the basepoints are paired, and the relation has arbitrarily small distortion. -/
def PointedGHConverges (X : ℕ → Type u) [∀ i, MetricSpace (X i)]
    (p : ∀ i, X i) (Y : Type v) [MetricSpace Y] (q : Y) : Prop :=
  ∀ (r ε : ℝ), 0 < r → 0 < ε → ∃ N : ℕ, ∀ i > N,
    ∃ C : X i → Y → Prop,
      C (p i) q ∧
      (∀ x ∈ Metric.closedBall (p i) r, ∃ y, C x y) ∧
      (∀ y ∈ Metric.closedBall q r, ∃ x, C x y) ∧
      (∀ x x' y y', C x y → C x' y' → |dist x x' - dist y y'| < ε)

/--
Pointed version of Perelman stability theorem, asked by asv on MathOverflow.
https://mathoverflow.net/questions/338538

If pointed complete Alexandrov spaces of dimension `n` converge to a pointed
complete Alexandrov space of the same dimension, the question asks whether for
each positive radius the corresponding closed balls are eventually homeomorphic.

The phrase `n-dimensional complete Alexandrov spaces` uses Hausdorff dimension
and the complete, locally compact geodesic convention with curvature bounded
below. The wording specifies Alexandrov spaces without a uniform lower-bound
parameter, so each space has its own bound. One may take that bound nonpositive
by monotonicity of Alexandrov lower curvature bounds.
Point-on-side comparison follows the model triangles in Alexander, Kapovitch
and Petrunin, section 6.2. https://www.math.toronto.edu/vtk/the-defs-CBB.pdf
The phrase `converges in the Gromov-Hausdorff sense` for the given pointed spaces
uses pointed Gromov–Hausdorff convergence. Small-distortion relations pair the
basepoints and cover both closed radius-`r` balls in their projections. A pair
may cross the radius cutoff by at most the distortion, using the basepoint pair.
The phrase `the closed balls ... are homeomorphic` uses the subspace topologies.
The threshold depends on `R` and the index inequality is strict, as in
`for all i > i(R)`.

For a nondegenerate check, consider flat cylinders of circumference
`2 + 2 / (i + 1)` converging to circumference `2`. The radius-one ball is a
disk in each approximant. In the limit it is a disk with two boundary points
identified and retracts onto the horizontal circle. On a grid of eight angular
phases and five heights, numerical checks for indices 0, 1, 9, 99 and 999
compared pairwise distances under phase matching and the distance to the
antipode. The maximum sampled distortion was `1 / (i + 1)` and the antipode
distance was `1 + 1 / (i + 1)`, compared with `1` in the limit. The comparison
formulas were also checked on collinear triples in the two model geometries.

Not stated here: the open-ended request for a modified version that is true.
-/
theorem main :
    ∀ (n : ℕ) (X : ℕ → Type u) [∀ i, MetricSpace (X i)]
      (p : ∀ i, X i) (Y : Type v) [MetricSpace Y] (q : Y),
    (∀ i, IsAlexandrov (X i) n) → IsAlexandrov Y n →
    PointedGHConverges X p Y q → ∀ (R : ℝ), 0 < R → ∃ N : ℕ, ∀ i > N,
      Nonempty (Metric.closedBall (p i) R ≃ₜ Metric.closedBall q R) := by
  sorry

end OMA.S_mo_338538
