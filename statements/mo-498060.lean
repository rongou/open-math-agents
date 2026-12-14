import Mathlib

/-!
# Spheres have zero weight for stationary integral varifolds

Source: https://mathoverflow.net/questions/498060 (Y.Guo, CC BY-SA)
Credit: @Eloitor

We use the positive dimension convention implicit in the question's discussion
of (n − 1)-rectifiable slices. In dimension zero a single point on the sphere
would be a stationary counterexample.

The affirmative answer follows from U. Menne, arXiv:0808.3665, Theorem 1.
On the covering C² submanifolds the mean curvature vanishes almost everywhere
for the weight measure. The squared distance to the origin then has intrinsic
Laplacian 2n there, whereas its Hessian vanishes almost everywhere on each
fixed level set.
-/

namespace OMA.S_mo_498060

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- At x the rescaled weight converges weakly on compactly supported tests
to m times Euclidean n-dimensional Hausdorff measure on the plane P. -/
def HasTangentPlane (n : ℕ) (μ : Measure (Space d)) (x : Space d)
    (m : ℕ) (P : Submodule ℝ (Space d)) : Prop :=
  Module.finrank ℝ P = n ∧
    ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun r : ℝ => (∫ y, φ (r⁻¹ • (y - x)) ∂μ) / r ^ n)
        (𝓝[>] 0)
        (𝓝 ((m : ℝ) * ∫ v in (P : Set (Space d)), φ v ∂(Measure.euclideanHausdorffMeasure n)))

/-- The pair (μ,T) represents the weight and unoriented tangent planes of
an integral varifold. Extend the integer multiplicity θ by zero off M.
The countable Lipschitz images cover M up to an n-dimensional null set. -/
def IsIntegralVarifold (n : ℕ) (μ : Measure (Space d))
    (T : Space d → Submodule ℝ (Space d)) : Prop :=
  IsLocallyFiniteMeasure μ ∧
    (∃ f : ℕ → Space n → Space d,
      (∀ i, ∃ L : ℝ≥0, LipschitzWith L (f i)) ∧ μ (⋃ i, range (f i))ᶜ = 0) ∧
    ∃ θ : Space d → ℕ, Measurable θ ∧
      μ = (Measure.euclideanHausdorffMeasure n).withDensity (fun x => (θ x : ℝ≥0∞)) ∧
      ∀ᵐ x ∂μ, 0 < θ x ∧ HasTangentPlane n μ x (θ x) (T x)

/-- Taking the trace after orthogonal projection sums the derivatives
along an orthonormal basis of the tangent plane. -/
noncomputable def tangentialDiv (T : Space d → Submodule ℝ (Space d))
    (X : Space d → Space d) (x : Space d) : ℝ :=
  LinearMap.trace ℝ (Space d)
    ((fderiv ℝ X x).toLinearMap.comp (T x).starProjection.toLinearMap)

/-- The first variation vanishes for every compactly supported C¹ vector field. -/
def Stationary (μ : Measure (Space d)) (T : Space d → Submodule ℝ (Space d)) : Prop :=
  ∀ X : Space d → Space d, ContDiff ℝ 1 X → HasCompactSupport X →
    Integrable (tangentialDiv T X) μ ∧ (∫ x, tangentialDiv T X x ∂μ) = 0

theorem main :
    ∀ (n k : ℕ), 0 < n →
      ∀ (μ : Measure (Space (n + k))) (T : Space (n + k) → Submodule ℝ (Space (n + k))),
        IsIntegralVarifold n μ T → Stationary μ T →
          ∀ ρ : ℝ, μ (Metric.sphere 0 ρ) = 0 := by
  sorry

end OMA.S_mo_498060

