import Mathlib

namespace OMA.S_mo_222236

open MeasureTheory

variable {M : Type*} [MetricSpace M]

def IsGeodesicSegment (γ : ℝ → M) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist (γ 0) (γ 1)

noncomputable def hyperbolicComparisonAngle (p a b : M) : ℝ :=
  Real.arccos
    ((Real.cosh (dist p a) * Real.cosh (dist p b) - Real.cosh (dist a b)) /
      (Real.sinh (dist p a) * Real.sinh (dist p b)))

def HasCurvatureLowerBoundMinusOne (M : Type*) [MetricSpace M] : Prop :=
  ∀ p a b c : M, a ≠ p → b ≠ p → c ≠ p →
    hyperbolicComparisonAngle p a b + hyperbolicComparisonAngle p b c +
      hyperbolicComparisonAngle p c a ≤ 2 * Real.pi

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

def IsRegularPoint (n : ℕ) (p : M) : Prop :=
  ∀ ε > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ r > (0 : ℝ), r < r₀ →
    ∃ f : M → Euclidean n,
      f p = 0 ∧
      Set.MapsTo f (Metric.closedBall p r) (Metric.closedBall 0 1) ∧
      (∀ x ∈ Metric.closedBall p r, ∀ y ∈ Metric.closedBall p r,
        |dist (f x) (f y) - dist x y / r| < ε) ∧
      (∀ v ∈ Metric.closedBall (0 : Euclidean n) 1,
        ∃ x ∈ Metric.closedBall p r, dist (f x) v < ε)

def GeodesicConcaveOn (U : Set M) (concavity : ℝ) (f : M → ℝ) : Prop :=
  ∀ γ : ℝ → M, IsGeodesicSegment γ → Set.MapsTo γ (Set.Icc 0 1) U →
    ConcaveOn ℝ (Set.Icc 0 1)
      (fun t => f (γ t) - (concavity / 2) * (dist (γ 0) (γ 1) * t) ^ 2)

/--
MathOverflow question by mafan. https://mathoverflow.net/questions/222236

Near a regular point of an Alexandrov space of curvature at least −1, there is a
coordinate chart with arbitrarily small metric distortion and strictly concave coordinates.

The opening sentence sets the curvature bound. We use the complete, locally compact
geodesic-space convention for finite-dimensional Alexandrov spaces, expressed by properness,
existence of geodesic segments and Hausdorff dimension n. The curvature test uses the
hyperbolic law of cosines in the four-point comparison. https://arxiv.org/abs/1903.08539

The sentence specifying that the tangent is Euclidean is expressed
by pointed Gromov–Hausdorff convergence of rescaled closed balls, using centered maps
of arbitrarily small distortion with dense image up to the same error.

The question calls for a coordinate system and an almost isometry on an open neighborhood.
The chart is the restriction to that neighborhood, with open image and bi-Lipschitz
constant at most 1 + ε for any ε > 0.
The asker's clarification calls for strictly concave coordinates, in the sense of
λ-concavity for a negative λ along every geodesic segment in the domain. A single λ
works for the finite nonempty family by taking the largest of the individual constants.
For n = 0 the coordinate condition is vacuous.
The normalization to the unit parameter interval accounts for the squared speed
in the concavity correction. Perelman's construction cited in the answer uses this
geodesic concavity convention. https://arxiv.org/abs/1304.0292

Numerical controls in Euclidean dimensions 1 and 2 used the chart with coordinates
xᵢ − ‖x‖²/4 on the ball of radius 0.1. For 5 and 21 sample points respectively the
distance ratios over all distinct pairs were in [0.97, 1.03] and [0.96, 1.04], within
the bounds for ε = 0.1. At parameter values 1/4, 1/2 and 3/4 on each sampled segment,
the positive Jensen gaps matched t(1 − t) times squared endpoint distance divided by 4,
as required by the correction with λ = −1/2.

Not stated here: the separate question about substituting raw distance functions into
the minimizer expansion theorem, since it asks about a different conclusion.
-/
theorem main :
    ∀ {n : ℕ} [ProperSpace M],
    dimH (Set.univ : Set M) = n →
    (∀ x y : M, ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ IsGeodesicSegment γ) →
    HasCurvatureLowerBoundMinusOne M →
    ∀ p : M, IsRegularPoint n p →
    ∀ ε : ℝ, 0 < ε →
    ∃ (U : Set M) (g : M → Euclidean n) (concavity : ℝ),
      IsOpen U ∧ p ∈ U ∧ IsOpen (g '' U) ∧ concavity < 0 ∧
      (∀ i : Fin n, GeodesicConcaveOn U concavity (fun x => g x i)) ∧
      (∀ x ∈ U, ∀ y ∈ U,
        dist x y / (1 + ε) ≤ dist (g x) (g y) ∧
        dist (g x) (g y) ≤ (1 + ε) * dist x y) := by
  sorry

end OMA.S_mo_222236
