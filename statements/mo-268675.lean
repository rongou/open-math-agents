import Mathlib

/-!
# Fibered 3-manifolds over circle with harmonic projection map

Source: https://mathoverflow.net/questions/268675
Asked by Donghao.
Credit: @evnsnclr

For any smooth Riemannian metric on a closed connected smooth 3-manifold
fibered over the unit circle, is a harmonic map homotopic to the bundle
projection itself a smooth bundle projection?

The question specifies a surface bundle, hence the three-dimensional model.
We use the usual Hausdorff, second-countable smooth manifolds. Compactness and
absence of boundary use the closed-manifold setting of ThiKu's Ehresmann
comment (https://mathoverflow.net/q/268675#comment664444_268675) and the
question's Poisson equation without boundary conditions. Connectedness uses
the stated uniqueness up to a single circle translation. Both occurrences
of bundle projection use the equivalent surjective submersion formulation
explicitly requested by Donghao in
https://mathoverflow.net/q/268675#comment664534_268675.
The target is the standard unit circle. The local real lifts in the question
use angles in radians. The constant scaling from turns to radians preserves
the local Laplace equation.

Not stated here: sufficient topological or metric conditions and the
hyperbolic-metric case, which are separate follow-up questions.

The harmonicity predicate uses the coordinate Laplace–Beltrami formula.
For the flat metric it reduces to the sum of
second partial derivatives, so the angle projection on a flat product
three-torus satisfies both hypothesis and conclusion. For the metric
diag(exp(2x), 1, 1) and lift x² + 2y² + 3z², a centered-difference check of
the flux divergence divided by the volume density at 27 grid points agreed
with the analytic Laplacian 10 + 2(1 − x) exp(−2x) to within 3e−10.
The counterexample on the closed connected product S² × S¹ fits the stated
scope. Its circle-valued map has critical points and agrees with the
projection near the glued ends of the cylinder. https://mathoverflow.net/a/319133
-/

namespace OMA.S_mo_268675

open scoped Manifold ContDiff

abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]

abbrev Metric :=
  Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ E (TangentSpace (𝓡 3) : M → Type _)

/-- The metric matrix in the chart centered at `x`, at a coordinate point `y`. -/
noncomputable def coordinateMetric (g : Metric (M := M)) (x : M) (y : E) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let e := extChartAt (𝓡 3) x
  let D := mfderiv (𝓡 3) (𝓡 3) e.symm y
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  fun i j ↦ g.inner (e.symm y) (D (b i)) (D (b j))

/-- The coordinate Laplace–Beltrami equation for local real lifts of the circle-valued map. -/
def Harmonic (g : Metric (M := M)) (f : M → Circle) : Prop :=
  ∀ x : M,
    let e := extChartAt (𝓡 3) x
    ∃ (U : Set E) (u : E → ℝ),
      IsOpen U ∧ e x ∈ U ∧ U ⊆ e.target ∧
      ContDiffOn ℝ ∞ u U ∧
      (∀ y ∈ U, Circle.exp (u y) = f (e.symm y)) ∧
      let G := coordinateMetric g x
      let b := EuclideanSpace.basisFun (Fin 3) ℝ
      let flux := fun (i : Fin 3) (y : E) ↦
        Real.sqrt (G y).det * ∑ j, ((G y)⁻¹) i j * fderiv ℝ u y (b j)
      ∑ i, fderiv ℝ (flux i) (e x) (b i) = 0

theorem main :
    ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace E M] [IsManifold (𝓡 3) ∞ M]
      (g : Metric (M := M)) (p φ : C(M, Circle)),
      (Function.Surjective p ∧ Manifold.IsSubmersion (𝓡 3) (𝓡 1) ∞ p) →
      ContinuousMap.Homotopic p φ → Harmonic g φ →
      Function.Surjective φ ∧ Manifold.IsSubmersion (𝓡 3) (𝓡 1) ∞ φ := by
  sorry

end OMA.S_mo_268675
