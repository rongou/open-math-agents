import Mathlib

namespace OMA.S_mo_75812

open scoped Bundle ContDiff ENNReal Manifold
open Bundle MeasureTheory

/-- Normalize the diameter-based Hausdorff measure to agree with Lebesgue measure
on Euclidean space of the given dimension. -/
noncomputable def geometricMeasure (d : ℕ) (X : Type*) [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] : Measure X :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (2 : ℝ≥0∞) ^ d) •
    Measure.hausdorffMeasure (d : ℝ)

abbrev Model (m : ℕ) := EuclideanSpace ℝ (Fin m)

/--
MathOverflow question by user17314.
https://mathoverflow.net/questions/75812/how-to-estimate-isoperimetric-constant

Does two-sided control of the volumes of balls of radii strictly between zero and
one, together with the stated Sobolev and Poincaré inequalities, give a positive
isoperimetric lower bound uniform over all manifolds with those same constants?

The opening sentence specifies a closed Riemannian manifold. Here closed means
compact and without manifold boundary, using the smooth Euclidean manifold
model and its Riemannian length distance. The exponent 2m/(m-2) in condition 2
is the critical Sobolev exponent for m > 2. The integrals in conditions 2 and 3
are with respect to Riemannian volume, and the pointwise length of the gradient
is the operator norm of the differential of the real-valued function.
Condition 3 includes the square of the unnormalized integral of the function.

In the final question, a domain is a nonempty connected open set. Its boundary
area is the normalized codimension-one Hausdorff measure of the topological
boundary, which gives induced Riemannian area on smooth boundaries and allows
infinite area for rough boundaries. The same normalization in dimension m gives
Riemannian volume. The half-volume threshold includes equality.

Numerical controls used flat tori of side length 2 in dimensions 3 and 4.
At radii 1/4 and 1/2, the Euclidean ball volumes satisfied both bounds with
κ = 1/5 and the half-volume test. From the Euclidean sphere areas and those
volumes, the ratios at both radii agreed with 36π in dimension 3 and 128π²
in dimension 4. With f constantly 2, the zero gradient gave equality in the
individual Sobolev and Poincaré tests at C_S = 1/4 and C_P = 2^(-m).
-/
theorem main :
    ∀ (m : ℕ) (_ : 2 < m) (κ C_S C_P : ℝ),
      ∃ I : ℝ, 0 < I ∧
        ∀ (X : Type*) [EMetricSpace X] [CompactSpace X] [SecondCountableTopology X]
          [ChartedSpace (Model m) X] [IsManifold 𝓘(ℝ, Model m) ∞ X]
          [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, Model m) x)]
          [IsContMDiffRiemannianBundle 𝓘(ℝ, Model m) ∞ (Model m)
            (fun x : X => TangentSpace 𝓘(ℝ, Model m) x)]
          [IsRiemannianManifold 𝓘(ℝ, Model m) X] [MeasurableSpace X] [BorelSpace X],
          let μ := geometricMeasure m X
          let Vol := fun s : Set X => (μ s).toReal
          let gradSq := fun (f : X → ℝ) (x : X) =>
            ‖mfderiv 𝓘(ℝ, Model m) 𝓘(ℝ, ℝ) f x‖ ^ 2
          (∀ (x : X) (r : ℝ), 0 < r → r < 1 →
            κ * r ^ m ≤ Vol (Metric.eball x (ENNReal.ofReal r)) ∧
              Vol (Metric.eball x (ENNReal.ofReal r)) ≤ κ⁻¹ * r ^ m) →
          (∀ f : X → ℝ, ContMDiff 𝓘(ℝ, Model m) 𝓘(ℝ, ℝ) 1 f →
            (∫ x, |f x| ^ (2 * (m : ℝ) / ((m : ℝ) - 2)) ∂μ) ^
                (((m : ℝ) - 2) / (m : ℝ)) ≤
              C_S * (∫ x, |f x| ^ 2 + gradSq f x ∂μ)) →
          (∀ f : X → ℝ, ContMDiff 𝓘(ℝ, Model m) 𝓘(ℝ, ℝ) 1 f →
            (∫ x, |f x| ^ 2 ∂μ) ≤ C_P *
              ((∫ x, gradSq f x ∂μ) + (∫ x, f x ∂μ) ^ 2)) →
          ∀ Ω : Set X, IsOpen Ω → IsConnected Ω → Vol Ω ≤ Vol Set.univ / 2 →
            ENNReal.ofReal I ≤
              (geometricMeasure (m - 1) X (frontier Ω)) ^ m /
                (ENNReal.ofReal (Vol Ω)) ^ (m - 1) := by
  sorry

end OMA.S_mo_75812
