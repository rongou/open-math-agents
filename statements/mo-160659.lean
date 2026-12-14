import Mathlib

/-!
# A question about the first eigenvalue for two Kähler metrics

Source: https://mathoverflow.net/questions/160659
Asked by Daniel. Credit: @evnsnclr

For two Kähler metrics on the same complex manifold of dimension n, each with
total top wedge volume one, Daniel asks for the lower bound
`λ₁(ω') ≥ (1/2)^(n+1) λ₁(ω)` under `(1/2)ω ≤ ω' ≤ 2ω`.
Both eigenvalues are the infima of the displayed energy-over-variance quotients.

The opening reference to Tian's Theorem 1.6 supplies the compact complex
manifold setting, with no boundary. Here M has its Borel measurable
structure. The phrase ‘first eigenvalue’ and the displayed infimum use the
usual connected, positive-dimensional setting for the first nonzero
eigenvalue, as in Tian's Lemma 4.1. The condition `|∇v| ≠ 0` in that
infimum means the differential of the real C¹ test function is nonzero
somewhere. The differential can be used for both metrics since the gradient
vanishes exactly where the differential vanishes.
https://webhomes.maths.ed.ac.uk/cheltsov/cambridge/pdf/tian97.pdf

A Kähler metric is given by its smooth real Riemannian bilinear forms in
holomorphic charts. They are positive definite, symmetric, compatible with
multiplication by i and the chart transitions, and their associated two-form
ω(u,v) = g(iu,v) is closed by the cyclic derivative formula. The order on the
Kähler forms is the corresponding quadratic form order on the metrics. In
the question's integrals, ω^n denotes the top wedge power, so its chart density
is n! times the square root of the real metric determinant. The squared
gradient norm uses the inverse real metric on the differential.

Numerical controls used unit square complex tori with diagonal metric factors
(1), (1/2, 2), (1/2, 1, 2), and (1/2, 1/2, 2, 2) against the identity.
The minima over nonzero Fourier wavevectors with entries −1, 0, 1 gave
eigenvalue ratios 1, 1/2, 1/2, 1/2, respectively, against the bounds
1/4, 1/8, 1/16, 1/32. The common metric scale in each dimension makes the
top wedge mass one. On the square complex one-torus, a 4096-point quadrature
for v = 3 + cos(2πx) gave variances 0.5 and 0.4375 for densities 1 and
1 + 0.5 cos(2πx), both by the displayed denominator and by direct centering.
The corresponding Rayleigh quotients were 39.4784 and 45.1182.
-/

namespace OMA.S_mo_160659

open MeasureTheory Set
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

abbrev Coordinates (n : ℕ) := Fin n → ℂ

abbrev MetricForm (n : ℕ) := Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ

variable [ChartedSpace (Coordinates n) M]

noncomputable def realCoordinateBasis (n : ℕ) :
    Module.Basis (Fin n × Fin 2) ℝ (Coordinates n) :=
  (Pi.basis fun _ : Fin n => Complex.basisOneI).reindex (Equiv.sigmaEquivProd _ _)

noncomputable def metricMatrix (g : MetricForm n) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  fun i j => g (realCoordinateBasis n i) (realCoordinateBasis n j)

def mulI (u : Coordinates n) : Coordinates n := fun i => Complex.I * u i

structure KahlerMetric (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [MeasurableSpace M] where
  metric : M → Coordinates n → MetricForm n
  smooth : ∀ c, ContDiffOn ℝ ∞ (metric c) (chartAt (Coordinates n) c).target
  symmetric : ∀ c, ∀ z ∈ (chartAt (Coordinates n) c).target, ∀ u v,
    metric c z u v = metric c z v u
  positive : ∀ c, ∀ z ∈ (chartAt (Coordinates n) c).target, ∀ u ≠ 0, 0 < metric c z u u
  hermitian : ∀ c, ∀ z ∈ (chartAt (Coordinates n) c).target, ∀ u v,
    metric c z (mulI u) (mulI v) = metric c z u v
  compatible : ∀ a b p, p ∈ (chartAt (Coordinates n) a).source →
    p ∈ (chartAt (Coordinates n) b).source → ∀ u v,
      let e := chartAt (Coordinates n) a
      let e' := chartAt (Coordinates n) b
      let D := fderiv ℝ (fun z => e' (e.symm z)) (e p)
      metric a (e p) u v = metric b (e' p) (D u) (D v)
  closed : ∀ c, ∀ z ∈ (chartAt (Coordinates n) c).target, ∀ u v w,
    let D := fderiv ℝ (metric c) z
    D u (mulI v) w + D v (mulI w) u + D w (mulI u) v = 0
  topWedge : Measure M
  topWedge_in_chart : ∀ c,
    let e := chartAt (Coordinates n) c
    Measure.map e (topWedge.restrict e.source) =
      (volume.restrict e.target).withDensity
        (fun z => ENNReal.ofReal ((n.factorial : ℝ) * Real.sqrt (metricMatrix (metric c z)).det))

noncomputable def chartDifferential (v : M → ℝ) (x : M) : Coordinates n →L[ℝ] ℝ :=
  let e := chartAt (Coordinates n) x
  fderiv ℝ (fun z => v (e.symm z)) (e x)

def IsTestFunction (v : M → ℝ) : Prop :=
  (∀ c : M, let e := chartAt (Coordinates n) c
    ContDiffOn ℝ 1 (fun z => v (e.symm z)) e.target) ∧
  ∃ x : M, chartDifferential (n := n) v x ≠ 0

variable [MeasurableSpace M]

noncomputable def gradientNormSq (g : KahlerMetric n M) (v : M → ℝ) (x : M) : ℝ :=
  let A := metricMatrix (g.metric x (chartAt (Coordinates n) x x))
  let d := fun i => chartDifferential v x (realCoordinateBasis n i)
  dotProduct d (A⁻¹.mulVec d)

noncomputable def firstEigenvalue (g : KahlerMetric n M) : ℝ :=
  sInf {q | ∃ v : M → ℝ, IsTestFunction (n := n) v ∧
    q = (∫ x, gradientNormSq g v x ∂g.topWedge) /
      ((∫ x, (v x)^2 ∂g.topWedge) - (∫ x, v x ∂g.topWedge)^2)}

theorem main :
    ∀ {n : ℕ}, 0 < n → ∀ {M : Type*} [TopologicalSpace M] [T2Space M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Coordinates n) M]
      [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (g g' : KahlerMetric n M),
      g.topWedge univ = 1 → g'.topWedge univ = 1 →
      (∀ c, ∀ z ∈ (chartAt (Coordinates n) c).target, ∀ u,
        (1 / 2 : ℝ) * g.metric c z u u ≤ g'.metric c z u u ∧
        g'.metric c z u u ≤ 2 * g.metric c z u u) →
      (1 / 2 : ℝ)^(n + 1) * firstEigenvalue g ≤ firstEigenvalue g' := by
  sorry

end OMA.S_mo_160659
