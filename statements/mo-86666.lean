import Mathlib

namespace OMA.S_mo_86666

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SmoothModel (n : ℕ) := 𝓘(ℝ, Model n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
variable [IsManifold (SmoothModel n) ∞ M]

abbrev Tangent (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M] :=
  TangentSpace (SmoothModel n) (M := M)

variable [RiemannianBundle (Tangent n M)]

/-- The Riemannian volume density is the square root of the Gram determinant
of the coordinate tangent vectors. -/
def volumeDensity (a : M) (y : Model n) : ℝ≥0∞ :=
  let e := (extChartAt (SmoothModel n) a).symm
  let v (i : Fin n) := mfderiv (SmoothModel n) (SmoothModel n) e y
    (EuclideanSpace.basisFun (Fin n) ℝ i)
  ENNReal.ofReal (Real.sqrt (Matrix.det (fun i j => inner ℝ (v i) (v j) :
    Matrix (Fin n) (Fin n) ℝ)))

def IsRiemannianVolume [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ a : M,
    let e := extChartAt (SmoothModel n) a
    Measure.map e (μ.restrict e.source) =
      (volume.restrict e.target).withDensity (volumeDensity a)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : M → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
variable [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

abbrev Time := Set.Ici (0 : ℝ)

/-- Extend the time variable to ℝ for differentiation on the open positive-time domain. -/
def sectionAtTime (u : Time → (x : M) → E x) (t : ℝ) (x : M) : E x :=
  if ht : 0 ≤ t then u ⟨t, ht⟩ x else 0

/-- The tangent vector is extended using a local tangent-bundle trivialization.
The second term makes the diagonal Hessian independent of this extension. -/
def hessianDiagonal
    (D : CovariantDerivative (SmoothModel n) (Model n) (Tangent n M))
    (cov : CovariantDerivative (SmoothModel n) F E)
    (s : (x : M) → E x) (x : M) (v : Tangent n M x) : E x :=
  let X := FiberBundle.extend (Model n) v
  cov (fun y => cov s y (X y)) x v - cov s x (D X x v)

def SolvesHeat [MeasurableSpace M] (μ : Measure M)
    (D : CovariantDerivative (SmoothModel n) (Model n) (Tangent n M))
    (cov : CovariantDerivative (SmoothModel n) F E)
    (K : (x : M) → E x →L[ℝ] E x) (u₀ : (x : M) → E x)
    (u : Time → (x : M) → E x) : Prop :=
  (u ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩ = u₀) ∧
  ContinuousOn (fun z : ℝ × M => TotalSpace.mk' F z.2 (sectionAtTime u z.1 z.2))
    (Set.Ici 0 ×ˢ Set.univ) ∧
  ContMDiffOn (𝓘(ℝ, ℝ).prod (SmoothModel n)) ((SmoothModel n).prod 𝓘(ℝ, F)) ∞
    (fun z : ℝ × M => TotalSpace.mk' F z.2 (sectionAtTime u z.1 z.2))
    (Set.Ioi 0 ×ˢ Set.univ) ∧
  (∀ (t : ℝ), 0 < t → ∀ (x : M) (b : OrthonormalBasis (Fin n) ℝ (Tangent n M x)),
    deriv (fun τ => sectionAtTime u τ x) t =
      (∑ i, hessianDiagonal D cov (sectionAtTime u t) x (b i)) +
        K x (sectionAtTime u t x)) ∧
  (∀ (t : Time) (p : ℝ≥0∞), 1 ≤ p → MemLp (fun x => ‖u t x‖) p μ)

/--
Deane Yang, https://mathoverflow.net/questions/86666

Every smooth compactly supported section of a smooth real vector bundle with a
smooth fiber inner product and compatible connection over a complete Riemannian
manifold has a unique global solution to the indicated connection heat equation
with a smooth zeroth-order bundle endomorphism. The equation holds classically
at positive times, where the solution is smooth. The spatial L^p norm is finite
at every time and for all p from 1 through infinity.

The opening sentence uses the usual finite-dimensional, second-countable, boundaryless
smooth manifold and finite-rank vector bundle conventions. Complex bundle data can be
viewed as real bundle data with the real part of the fiber inner product. Completeness
uses the Riemannian path distance, with extended distances allowing disconnected manifolds. The phrase linear heat equation
makes K fiberwise linear. The displayed contraction denotes the trace of the covariant
Hessian, using the metric-compatible torsion-free connection D on the tangent bundle.
The measure is the Riemannian volume for that same metric, given by its coordinate
density. The initial data wording in the second addition gives the initial value,
attained continuously at time zero. The phrase for each t and p gives a finite norm
separately for each pair, with the essential supremum at p = ∞.

Not stated here: the request for references or a preferred proof method, which are
expository parts of the question.

Numerical controls in the Euclidean plane gave volume density 1 in Cartesian
coordinates and 6 for an inverse chart with Jacobian columns (2, 0) and (1, 3),
agreeing with the absolute Jacobian determinants. At (t, x, y) = (0.7, 0.3, -0.4),
centered differences with step 10⁻⁴ gave a residual below 5 × 10⁻⁹ when comparing
the time derivative of the standard heat kernel to the sum of its spatial second
derivatives with the flat connection and K = 0.

The slice-bound interpretation also admits the Chung–Kim null solution, reproduced
in Ferretti, Example 2.3 (https://doi.org/10.1017/S001309150000095X).
Its contour integral has finite L¹ and L∞ norms on each positive-time slice.
Multiplying by a one-dimensional heat kernel at time t + 1 yields the same
nonuniqueness on the Euclidean plane, with K = 0. For the one-dimensional contour
formula at (t, x) = (1, 0.3), midpoint quadrature with horizontal cutoff 5 and 4096
panels per segment gave approximately −0.379152. Using left edges 0 and 1 changed
the value by less than 2 × 10⁻⁷, as expected from contour independence.
-/
theorem main :
    ∀ {n : ℕ} {M : Type*} [EMetricSpace M] [CompleteSpace M] [SecondCountableTopology M]
    [ChartedSpace (Model n) M] [IsManifold (SmoothModel n) ∞ M]
    [RiemannianBundle (Tangent n M)]
    [IsContMDiffRiemannianBundle (SmoothModel n) ∞ (Model n) (Tangent n M)]
    [IsRiemannianManifold (SmoothModel n) M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) (hμ : IsRiemannianVolume (n := n) μ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : M → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E (SmoothModel n)]
    [IsContMDiffRiemannianBundle (SmoothModel n) ∞ F E]
    (D : CovariantDerivative (SmoothModel n) (Model n) (Tangent n M))
    [CovariantDerivative.ContMDiffCovariantDerivative D ∞]
    (hD :
      letI : IsContMDiffRiemannianBundle (SmoothModel n) 1 (Model n) (Tangent n M) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) ENat.LEInfty.out
      D.IsMetricCompatible)
    (hTorsion : D.torsion = 0)
    (cov : CovariantDerivative (SmoothModel n) F E) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : cov.IsMetricCompatible)
    (K : (x : M) → E x →L[ℝ] E x)
    (hK : ContMDiff (SmoothModel n) ((SmoothModel n).prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] F) x (K x)))
    (u₀ : (x : M) → E x)
    (hu₀ : ContMDiff (SmoothModel n) ((SmoothModel n).prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (u₀ x)))
    (hcompact : IsCompact (closure {x | u₀ x ≠ 0})),
    ∃! u, SolvesHeat μ D cov K u₀ u := by
  sorry

end

end OMA.S_mo_86666
