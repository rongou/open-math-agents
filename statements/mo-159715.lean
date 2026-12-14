import Mathlib

namespace OMA.S_mo_159715

open Bundle Manifold
open scoped ContDiff

/-- A minimizing geodesic from `p` to `x`, parametrized at constant speed on `[0,1]`.
In the intrinsic Riemannian metric, this is equivalently a curve on which distance
between any two parameter values equals their separation times the total length. -/
def IsMinimizingGeodesic {M : Type*} [MetricSpace M] (p x : M)
    (γ : unitInterval → M) : Prop :=
  γ 0 = p ∧ γ 1 = x ∧
    ∀ s t : unitInterval, dist (γ s) (γ t) = dist p x * |(s : ℝ) - (t : ℝ)|

/--
MathOverflow question by Poincare-Lelong.
https://mathoverflow.net/questions/159715

Part 1 asks whether the distance from a fixed point `p` on a smooth complete
Riemannian manifold is smooth near any point `x` joined to `p` by exactly one
minimizing geodesic.

The opening sentence specifying a smooth complete Riemannian manifold uses
the usual finite-dimensional, boundaryless convention. Completeness is for
the metric and `IsRiemannianManifold` identifies that metric with the intrinsic
Riemannian distance. The same sentence defines `r(x) = d(p,x)` on all of
`M` as a real-valued distance, so `M` is taken to be connected. The first
sentence of Part 1 explicitly excludes `p` from the smoothness domain, so
the question about extending that domain concerns `x ≠ p`.

In the question about a unique minimal geodesic, the geodesic runs from
`p` at time zero to `x` at time one with constant speed, fixing its
parametrization. Smoothness at `x` means smoothness on an open neighborhood
of `x`, as in the smoothness domain in Part 1 and Petrunin's answer.
https://mathoverflow.net/a/159717

Not stated here: Part 2 asks for a separate existence example with conjugacy
and uniqueness. Part 1 is the smoothness implication in the title.

Numerical controls used all pairs of eighth-grid parameter values. For the
plane segment from `(0,0)` to `(3,4)`, Euclidean distances matched the
parameter separations scaled by 5. With step size `10⁻⁵`, the two radial
one-sided slopes were approximately 1 at the endpoint and were 1 and −1
at the base point. On the unit circle, both antipodal semicircles matched
the scaled-distance condition using shortest angular distances and length
`π`. Their endpoints coincided and their midpoints were distance `π`
apart. The angular one-sided slopes at the antipode were approximately
−1 and 1, consistent with the failure of smoothness and of uniqueness there.
-/
theorem main :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [CompleteSpace M] [ConnectedSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M]
    (p x : M), x ≠ p →
      (∃! γ : unitInterval → M, IsMinimizingGeodesic p x γ) →
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y : M ↦ dist p y) U := by
  sorry

end OMA.S_mo_159715
