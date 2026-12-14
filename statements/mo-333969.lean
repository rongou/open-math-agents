import Mathlib

namespace OMA.S_mo_333969

open Bundle Manifold
open scoped ContDiff

universe u

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

section

variable {n : ℕ} {M : Type u} [EMetricSpace M] [ChartedSpace (Model n) M]

/-- A unit speed minimizing segment with its two designated endpoints. -/
structure GeodesicSegment (p x : M) where
  path : ℝ → M
  source : path 0 = p
  target : path (edist p x).toReal = x
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n) ∞ path (Set.Icc 0 (edist p x).toReal)
  isometry : Isometry (fun t : Set.Icc 0 (edist p x).toReal ↦ path t)

/-- The forward initial velocity of a segment. -/
noncomputable def GeodesicSegment.initialVelocity {p x : M}
    (g : GeodesicSegment (n := n) p x) : TangentSpace (𝓘(ℝ, Model n)) p :=
  g.source ▸ (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, Model n)
    g.path (Set.Icc 0 (edist p x).toReal) 0) 1

variable [IsManifold 𝓘(ℝ, Model n) ∞ M]

/-- Smoothness of a field as a section of the tangent bundle. -/
def IsSmoothField (X : (z : M) → TangentSpace (𝓘(ℝ, Model n)) z) : Prop :=
  ContMDiff 𝓘(ℝ, Model n) (𝓘(ℝ, Model n).prod 𝓘(ℝ, Model n)) ∞
    (fun z ↦ TotalSpace.mk' (Model n) z (X z))

variable [RiemannianBundle (TangentSpace (𝓘(ℝ, Model n)) : M → Type)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Model n) ∞ (Model n)
    (TangentSpace (𝓘(ℝ, Model n)) : M → Type)]

/-- Sectional curvature bounded below by minus one. The inequality multiplies the sectional
curvature formula by the Gram determinant, and so can also be evaluated on dependent vectors. -/
noncomputable def SectionalCurvatureAtLeastNegOne : Prop :=
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, Model n) 1 (Model n)
      (TangentSpace (𝓘(ℝ, Model n)) : M → Type) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) ENat.LEInfty.out
  ∃ cov : CovariantDerivative 𝓘(ℝ, Model n) (Model n) (TangentSpace (𝓘(ℝ, Model n)) : M → Type),
    CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
    cov.IsMetricCompatible ∧ cov.torsion = 0 ∧
    ∀ (X Y : (z : M) → TangentSpace (𝓘(ℝ, Model n)) z), IsSmoothField X → IsSmoothField Y →
      ∀ a : M,
        let curvature :=
          cov (fun z ↦ cov Y z (Y z)) a (X a) -
          cov (fun z ↦ cov Y z (X z)) a (Y a) -
          cov Y a (VectorField.mlieBracket 𝓘(ℝ, Model n) X Y a)
        let gram := inner ℝ (X a) (X a) * inner ℝ (Y a) (Y a) - inner ℝ (X a) (Y a) ^ 2
        (-gram) ≤ inner ℝ curvature (X a)

end

/--
MathOverflow question by mathmetricgeometry, https://mathoverflow.net/questions/333969.

Fix a dimension n and positive l and δ. Is there a positive radius depending only on these
three parameters such that in every Riemannian n-manifold without boundary and with sectional
curvature at least minus one, the following holds? If two geodesic segments from p go to points
at distance greater than l and their initial angle exceeds π/2 + δ, then for any point q on
either segment the open radius-r balls about p and q are homeomorphic.

The opening sentence specifies a smooth Riemannian manifold without boundary. The model is
Euclidean n-space and the manifold is second-countable. The opening sentence allows disconnected
manifolds, so the Riemannian path distance is extended, with infinite distance between components.
The endpoint equations force endpoint distances to be finite, so the segment parameter uses the
real value of the extended distance. The connection in the curvature definition is the Levi-Civita
connection, specified by metric compatibility and zero torsion. The references to distance
and the geodesics px and py are read with the metric-geometry convention of minimizing
segments. They are parametrized by arclength, and the angle is between their forward initial
tangent vectors. The reference to a point on either geodesic includes the full closed
parameter interval of each segment. The notation B in the final sentence denotes open balls
with their subspace topologies. The phrase depends only on n, l, δ places the radius before
the manifold and all point and geodesic choices.

Not stated here: the sequence and Gromov–Hausdorff limit formulation introduced by
Equivalently. The statement here is the first, single-manifold question from the title.

Anton Petrunin gives a complete hyperbolic cylinder counterexample at
https://mathoverflow.net/a/333995. As a numerical control in that cylinder with circle coordinate
of period one, for r = 0.05, 0.5, 2, and 6, I compared r to half the hyperbolic distance from a
lift of each center to its nearest nontrivial translate. The two centers were offset by 0.125
on either side of the radius threshold along a vertical geodesic. In each case one half-distance
was below r and the other above it. I also checked the curvature formula there gives −1 and that
opposite segments of length 2 satisfy the distance and angle inequalities for l = 1 and δ = 0.25.
For the extended distance convention, I also checked a disjoint union of two real lines.
Radius-one balls centered at 0 and 1 in the first line include points at distance 0.5 and
exclude points at distance 1 as well as points in the second line at infinite distance.
-/
theorem main :
    ∀ (n : ℕ) (l δ : ℝ), 0 < l → 0 < δ →
      ∃ r : ℝ, 0 < r ∧
        ∀ (M : Type u) [EMetricSpace M] [SecondCountableTopology M]
          [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
          [RiemannianBundle (TangentSpace (𝓘(ℝ, Model n)) : M → Type)]
          [IsContMDiffRiemannianBundle 𝓘(ℝ, Model n) ∞ (Model n)
            (TangentSpace (𝓘(ℝ, Model n)) : M → Type)]
          [IsRiemannianManifold 𝓘(ℝ, Model n) M],
          SectionalCurvatureAtLeastNegOne (n := n) (M := M) →
          ∀ (p x y : M) (px : GeodesicSegment (n := n) p x)
            (py : GeodesicSegment (n := n) p y),
            ENNReal.ofReal l < edist p x → ENNReal.ofReal l < edist p y →
            Real.pi / 2 + δ < InnerProductGeometry.angle px.initialVelocity py.initialVelocity →
            ∀ q : M,
              q ∈ px.path '' Set.Icc 0 (edist p x).toReal ∪
                  py.path '' Set.Icc 0 (edist p y).toReal →
                Nonempty (Metric.eball q (ENNReal.ofReal r) ≃ₜ Metric.eball p (ENNReal.ofReal r)) := by
  sorry

end OMA.S_mo_333969
