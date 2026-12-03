import Mathlib

/-!
# Nested convex hulls in a Hadamard manifold

Anton Petrunin asks whether every neighborhood of a finite set has a geodesic
convex hull containing the closure of the original hull in its interior.
https://mathoverflow.net/questions/463476/nested-convex-hulls-in-hadamard-manifold

We use the metric characterization of Hadamard manifolds. For a smooth
Riemannian manifold with its length distance, completeness and the CAT(0)
midpoint inequality characterize complete, simply connected manifolds of
nonpositive sectional curvature. See K.-T. Sturm, Probability measures on
metric spaces of nonpositive curvature, Definition 2.1 and Proposition 3.1.
-/

namespace OMA.S_mo_463476

open Manifold Bundle
open scoped Manifold ContDiff Bundle Topology

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Each pair of points has a midpoint satisfying the CAT(0) inequality. -/
def HasNPCMidpoints (M : Type*) [MetricSpace M] : Prop :=
  ∀ x y : M, ∃ m : M,
    dist x m = dist x y / 2 ∧ dist m y = dist x y / 2 ∧
    ∀ z : M, dist z m ^ 2 ≤
      (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4

/-- In a Hadamard manifold, the points on the unique geodesic segment
from x to y are exactly the points where the triangle inequality is an equality. -/
def IsGeodesicallyConvex {M : Type*} [MetricSpace M] (S : Set M) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z : M, dist x z + dist z y = dist x y → z ∈ S

/-- The ordinary geodesic convex hull. The supersets need not be closed. -/
def geodesicHull {M : Type*} [MetricSpace M] (S : Set M) : Set M :=
  ⋂₀ {U : Set M | S ⊆ U ∧ IsGeodesicallyConvex U}

theorem main :
    ∀ (n : ℕ) (M : Type*) [MetricSpace M] [Nonempty M] [CompleteSpace M]
      [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
      [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, Coordinates n) ∞ (Coordinates n)
        (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
      [IsRiemannianManifold 𝓘(ℝ, Coordinates n) M],
      HasNPCMidpoints M → ∀ F W : Set M, F.Finite → F ⊆ interior W →
      closure (geodesicHull F) ⊆ interior (geodesicHull W) := by
  sorry

end OMA.S_mo_463476
