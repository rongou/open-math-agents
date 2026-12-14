import Mathlib

namespace OMA.S_mo_440710

open scoped Manifold ContDiff

open Set

universe v

abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SmoothMetric {n : ℕ} (M : Type v) [TopologicalSpace M] [ChartedSpace (Eucl n) M]
    [IsManifold 𝓘(ℝ, Eucl n) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Eucl n) ∞ (Eucl n)
    (TangentSpace 𝓘(ℝ, Eucl n) : M → Type)

structure CompactChartSet {n : ℕ} (M : Type v) [TopologicalSpace M]
    [ChartedSpace (Eucl n) M] where
  center : M
  points : Set (Eucl n)
  isCompact : IsCompact points
  subset_target : points ⊆ (extChartAt 𝓘(ℝ, Eucl n) center).target

section

variable {n N : ℕ} {M : Type v} [TopologicalSpace M] [ChartedSpace (Eucl n) M]
  [IsManifold 𝓘(ℝ, Eucl n) ∞ M]

def SmoothIsometricEmbedding (g : SmoothMetric (n := n) M) (u : M → Eucl N) : Prop :=
  ContMDiff 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl N) ∞ u ∧
    Topology.IsEmbedding u ∧
    ∀ (x : M) (a b : TangentSpace 𝓘(ℝ, Eucl n) x),
      @inner ℝ (Eucl N) _ (mfderiv 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl N) u x a)
        (mfderiv 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl N) u x b) = g.inner x a b

noncomputable def metricCoefficient (g : SmoothMetric (n := n) M) (x : M) (i j : Fin n)
    (y : Eucl n) : ℝ :=
  let chart := extChartAt 𝓘(ℝ, Eucl n) x
  let fromChart := mfderiv 𝓘(ℝ, Eucl n) 𝓘(ℝ, Eucl n) chart.symm y
  g.inner (chart.symm y) (fromChart (EuclideanSpace.single i 1))
    (fromChart (EuclideanSpace.single j 1))

def MetricCloseOn (k : ℕ) (δ : ℝ) (K : CompactChartSet (n := n) M)
    (g h : SmoothMetric (n := n) M) : Prop :=
  ∀ (i j : Fin n) (r : ℕ), r ≤ k → ∀ y ∈ K.points,
    ‖iteratedFDeriv ℝ r
      (fun z ↦ metricCoefficient h K.center i j z - metricCoefficient g K.center i j z) y‖ < δ

end

/--
Dorian, Stability of Nash embedding, https://mathoverflow.net/questions/440710.

The compact-manifold question asks whether a given smooth isometric embedding into
a fixed Euclidean space can be approximated by smooth isometric embeddings into that
same space for every sufficiently small smooth perturbation of the metric.

The question starts with a smooth compact manifold and gives the hypersurface dimension
as an example. We use a Hausdorff smooth manifold without boundary and retain arbitrary
source and target dimensions. The reference to the Nash embedding theorem is read in the
smooth Riemannian sense. The embedding is smooth, is a topological embedding, and pulls
back the Euclidean metric to the given metric. Positive definiteness gives injectivity
of the differential.

The phrase some C^k topology for k ≥ 2 allows the order to depend on the given embedding
and metric. We use the usual C^k topology for metrics, given by finitely many uniform
bounds on derivatives of coordinate coefficients on compact subsets of chart targets.
The phrase close to u leaves the order of approximation for the map unspecified.
Here it means uniform C^0 approximation, with an arbitrary positive tolerance.

Not stated here: the unit-ball question and the analytic variants, which are separate
questions after the compact-manifold formulation.

For the dimension-three obstruction mentioned by Ben McKay, a compact test case
starts with the metric induced on the unit 3-sphere by the embedding sending
(x₁, x₂, x₃, x₄) to (x₁, x₂, x₃, (x₄ - 1)^3). In the first three
coordinates, the metric agrees with the flat metric through second order at
the north pole. Multiplying the metric by 1 + t(1 - x₄²) gives curvature
operator -2t times the identity at that point. Its determinant is negative
for t > 0. The hypersurface Gauss equation requires a nonnegative determinant.
Centered finite differences at steps 0.01 and 0.001 for t equal to 0, 1/4,
and 1/16 matched the entries of -2t times the identity within 1.3 × 10⁻¹⁰.
-/
theorem main :
    ∀ (n N : ℕ) (M : Type v) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (Eucl n) M] [IsManifold 𝓘(ℝ, Eucl n) ∞ M]
      (g : SmoothMetric (n := n) M) (u : M → Eucl N), SmoothIsometricEmbedding g u →
      ∃ k : ℕ, 2 ≤ k ∧ ∀ ε : ℝ, 0 < ε →
        ∃ (compacts : List (CompactChartSet (n := n) M)) (δ : ℝ), 0 < δ ∧
          ∀ h : SmoothMetric (n := n) M, (∀ K ∈ compacts, MetricCloseOn k δ K g h) →
            ∃ v : M → Eucl N, SmoothIsometricEmbedding h v ∧
              ∀ x : M, dist (v x) (u x) < ε := by
  sorry

end OMA.S_mo_440710
