import Mathlib

namespace OMA.S_mo_478725

open Bundle MeasureTheory Manifold
open scoped ContDiff ENNReal

noncomputable section

universe u v

abbrev Eucl (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m : ℕ}
variable {M : Type u} [EMetricSpace M] [ChartedSpace (Eucl (m + 1)) M]
variable [RiemannianBundle (fun p : M => TangentSpace (𝓡 (m + 1)) p)]

/-- The ambient metric in the Euclidean coordinates of the chart at p. -/
def chartMetric (p : M) (z a b : Eucl (m + 1)) : ℝ :=
  let invChart : Eucl (m + 1) → M := (extChartAt (𝓡 (m + 1)) p).symm
  let D := mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) invChart z
  inner ℝ (D a) (D b)

/-- The norm of the mean curvature of an embedded hypersurface, using the
average trace of its second fundamental form. The ambient connection term
is the Koszul formula paired with the unit normal in coordinates. -/
def meanCurvatureNorm {S : Type v} [TopologicalSpace S] [ChartedSpace (Eucl m) S]
    (f : S → M) (x : S) : ℝ :=
  let sourceChart := extChartAt (𝓡 m) x
  let targetChart := extChartAt (𝓡 (m + 1)) (f x)
  let z := sourceChart x
  let q := targetChart (f x)
  let φ : Eucl m → Eucl (m + 1) := fun y => targetChart (f (sourceChart.symm y))
  let G := chartMetric (m := m) (f x)
  sSup {r : ℝ | ∃ (e : Fin m → Eucl m) (ν : Eucl (m + 1)),
    let a := fun i => fderiv ℝ φ z (e i)
    (∀ i j, G q (a i) (a j) = if i = j then 1 else 0) ∧
    G q ν ν = 1 ∧
    (∀ i, G q (a i) ν = 0) ∧
    r = |∑ i, (G q (fderiv ℝ (fun y => fderiv ℝ φ y (e i)) z (e i)) ν +
      fderiv ℝ (fun y => G y (a i) ν) q (a i) -
      fderiv ℝ (fun y => G y (a i) (a i)) q ν / 2)| / (m : ℝ)}

/-- Hausdorff measure normalized to agree with Euclidean volume in dimension m. -/
def hausdorffArea (m : ℕ) (X : Type u) [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] : Measure X :=
  (volume (Metric.ball (0 : Eucl m) (1 / 2))) • Measure.hausdorffMeasure (m : ℝ)

/--
JMK, Diameter bounds by mean curvature and area.
https://mathoverflow.net/questions/478725

For each smooth Riemannian ambient manifold of dimension m + 1, do a constant C
and a function F of the area bound the extrinsic diameter of every closed
embedded hypersurface by C times the integral of the m-th power of the
mean curvature norm plus F of its m-dimensional Hausdorff measure?

The sentence allowing M to be compact or noncompact is read as a claim for
each fixed ambient manifold, with C and F independent of the hypersurface.
The phrase closed Sigma in M denotes a compact embedded hypersurface without
boundary. Connectedness and positive hypersurface dimension follow the
Wu–Zheng diameter estimate cited in the question. The power is the displayed
n - 1, with n = m + 1. Theorem 1 of the paper cited in the answer uses
the power m - 1 and assumes an upper sectional curvature bound and a
positive lower injectivity radius bound. https://arxiv.org/html/2412.04636v1

The norm of the average trace is used for mean curvature.
Changing to the full trace rescales C by a dimension-dependent factor.
The asker confirms Hausdorff measure on the hypersurface. The normalized
ambient Hausdorff measure on the image is pulled back along the embedding
for the integral.

Exact arithmetic checks in dimension two gave curvature norm 1/r on round
spheres of radii 1, 2, and 4. For the product of the real line and two
period-one circles with metric dt² + a(t)² dx² + a(t)⁻² dy², where
a(t) = 1 + t², the slices at t = 1, 2, 4, and 8 have area 1 and opposite
principal curvatures. The extrinsic distance between opposite points in the
first circle is at least t/2. A path visiting height below t/2 must travel
that far vertically, and a path staying at or above t/2 has length at least
a(t/2)/2 in the first circle. The four lower bounds are 1/2, 1, 2, and 4.

Not stated here: the intrinsic diameter variant, since the asker accepts
either diameter, and the accompanying request for references and ideas.
-/
theorem main :
    ∀ (m : ℕ), 1 ≤ m →
    ∀ (M : Type u) [EMetricSpace M] [SecondCountableTopology M]
      [MeasurableSpace M] [BorelSpace M]
      [ChartedSpace (Eucl (m + 1)) M] [IsManifold (𝓡 (m + 1)) ∞ M]
      [RiemannianBundle (fun p : M => TangentSpace (𝓡 (m + 1)) p)]
      [IsContMDiffRiemannianBundle (𝓡 (m + 1)) ∞ (Eucl (m + 1))
        (fun p : M => TangentSpace (𝓡 (m + 1)) p)]
      [IsRiemannianManifold (𝓡 (m + 1)) M],
    ∃ (C : ℝ) (F : ℝ → ℝ), 0 < C ∧
      ∀ (S : Type v) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
        [MeasurableSpace S] [BorelSpace S]
        [CompactSpace S] [ConnectedSpace S] [ChartedSpace (Eucl m) S]
        [IsManifold (𝓡 m) ∞ S] (f : S → M),
        IsSmoothEmbedding (𝓡 m) (𝓡 (m + 1)) ∞ f →
          (Metric.ediam (Set.range f)).toReal ≤
            C * (∫ x, meanCurvatureNorm (m := m) f x ^ m
              ∂(Measure.comap f (hausdorffArea m M))) +
            F ((hausdorffArea m M (Set.range f)).toReal) := by
  sorry

end

end OMA.S_mo_478725
