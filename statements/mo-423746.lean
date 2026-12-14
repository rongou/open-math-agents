import Mathlib

namespace OMA.S_mo_423746

open MeasureTheory
open scoped Manifold ContDiff ENNReal

abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable abbrev ComplexL2 {M : Type*} [MeasurableSpace M] (μ : Measure M) :=
  MeasureTheory.Lp ℂ 2 μ

abbrev SmoothMetric (d : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Model d) M] [IsManifold (𝓘(ℝ, Model d)) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, Model d)) ∞ (Model d)
    (TangentSpace (𝓘(ℝ, Model d)) : M → Type _)

/-- The volume density is the square root of the determinant of the metric
matrix in coordinates. The matrix uses derivatives of the inverse chart. -/
noncomputable def chartVolumeDensity {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model d) M] [IsManifold (𝓘(ℝ, Model d)) ∞ M]
    (g : SmoothMetric d M) (x : M) (z : Model d) : ℝ≥0∞ :=
  let e := extChartAt (𝓘(ℝ, Model d)) x
  let D := mfderiv (𝓘(ℝ, Model d)) (𝓘(ℝ, Model d)) e.symm z
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  ENNReal.ofReal (Real.sqrt (Matrix.det
    (fun i j ↦ g.inner (e.symm z) (D (b i)) (D (b j)) : Matrix (Fin d) (Fin d) ℝ)))

/-- A measure is the volume of the given metric if its restrictions to
chart sources have the Riemannian coordinate density in the chart. -/
def IsRiemannianVolume {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model d) M] [IsManifold (𝓘(ℝ, Model d)) ∞ M]
    [MeasurableSpace M] (g : SmoothMetric d M) (μ : Measure M) : Prop :=
  ∀ x : M,
    let e := extChartAt (𝓘(ℝ, Model d)) x
    Measure.map e (μ.restrict e.source) =
      (volume.restrict e.target).withDensity (chartVolumeDensity g x)

/-- The integral formula holds almost everywhere in the output variable,
as required for an equality of L² classes. -/
def HasIntegralKernel {M : Type*} [MeasurableSpace M] (μ : Measure M)
    (A : ComplexL2 μ →L[ℂ] ComplexL2 μ) (K : M × M → ℝ) : Prop :=
  ∀ f : ComplexL2 μ, (fun x ↦ A f x) =ᵐ[μ]
    fun x ↦ ∫ y, (K (x, y) : ℂ) * f y ∂μ

/-- For positive semidefinite A, its spectrum is real and nonnegative.
The function in the continuous functional calculus restricts to t ↦ t^(1/n)
on this spectrum. -/
noncomputable def functionalRoot {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (A : ComplexL2 μ →L[ℂ] ComplexL2 μ) (n : ℕ) : ComplexL2 μ →L[ℂ] ComplexL2 μ :=
  letI : ContinuousFunctionalCalculus ℂ (ComplexL2 μ →L[ℂ] ComplexL2 μ) IsStarNormal :=
    IsStarNormal.instContinuousFunctionalCalculus
  cfc (fun z : ℂ ↦ ((z.re ^ (1 / (n : ℝ)) : ℝ) : ℂ)) A

/--
Source https://mathoverflow.net/questions/423746, asked by Liviu Nicolaescu.

On a smooth compact Riemannian manifold, every positive integer functional
root of the positive semidefinite integral operator with a smooth, symmetric,
pointwise nonnegative real kernel again has a smooth Schwartz kernel.

The opening sentence uses a smooth compact Riemannian manifold, modeled here
on finite-dimensional real Euclidean space with the standard boundaryless
model. The measure in the displayed integral is the volume of the given
metric, specified by its coordinate density. Its finiteness follows from
compactness. In the displayed L² formula the scalar field is unspecified. We
use complex L² with a real kernel, so the operator and its roots also act on
the real subspace. The formula determines the bounded operator through
equality almost everywhere. This operator is compact by the smooth kernel
formula. Its positive semidefiniteness uses the order on Hilbert space operators.
The functional roots for positive integers use the continuous functional
calculus with exponent 1 / n on the nonnegative spectrum. The opening description
of smoothing via a smooth Schwartz kernel is also used for the root. The
pointwise nonnegativity assumption applies to the original kernel.

Control: on a circle of circumference one we sampled the kernel
1 + cos(2π(x − y)) at 32 equally spaced points. For n = 1, 2, 3 we
compared the sampled root kernel with the spectral action on the constant,
both first Fourier modes, and a second Fourier mode. We also compared its
n-fold composition with the input kernel. The errors were below 10⁻¹².

Not stated here: the open-ended question about positive eigenvalue decay, and
the Gaussian square-root example, which is a special case of the first
question.
-/
theorem main :
  ∀ {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ChartedSpace (Model d) M]
    [IsManifold (𝓘(ℝ, Model d)) ∞ M] [MeasurableSpace M] [BorelSpace M]
    (g : SmoothMetric d M) (μ : Measure M) [IsFiniteMeasure μ]
    (hμ : IsRiemannianVolume g μ)
    (K : M × M → ℝ)
    (hSmooth : ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, ℝ)) ∞ K)
    (hSymm : ∀ x y : M, K (x, y) = K (y, x))
    (hNonneg : ∀ p : M × M, 0 ≤ K p)
    (A : ComplexL2 μ →L[ℂ] ComplexL2 μ) (hA : HasIntegralKernel μ A K) (hPos : 0 ≤ A)
    (n : ℕ) (hn : 0 < n),
    ∃ L : M × M → ℝ,
      ContMDiff ((𝓘(ℝ, Model d)).prod (𝓘(ℝ, Model d))) (𝓘(ℝ, ℝ)) ∞ L ∧
        HasIntegralKernel μ (functionalRoot A n) L := by
  sorry

end OMA.S_mo_423746
