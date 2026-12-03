import Mathlib

/-!
# Fréchet mean and variance under mixing with a point mass

Do Tran, Benjamin Eltzner and Stephan Huckemann, *Smeariness Begets Finite
Sample Smeariness*, Section 3, proof of Theorem 6 through equation (4).
https://arxiv.org/abs/2103.00469

Mix the distribution of X with a point mass at its unique Fréchet mean,
giving the point mass weight κ. The squared-distance objective is the
corresponding weighted sum, the mean stays unique, and the population
variance is multiplied by 1 − κ. This step uses only the metric.
-/

namespace OMA.S_arxiv_2103_00469

open MeasureTheory

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

noncomputable def frechet (μ : Measure M) (p : M) : ℝ :=
  ∫ x, dist x p ^ 2 ∂μ

noncomputable def mixAt (μ : Measure M) (m : M) (κ : ℝ) : Measure M :=
  ENNReal.ofReal κ • Measure.dirac m + ENNReal.ofReal (1 - κ) • μ

theorem main : ∀ (μ : Measure M) [IsProbabilityMeasure μ] (m : M) (κ : ℝ),
    0 < κ → κ < 1 →
    (∀ p : M, Integrable (fun x : M ↦ dist x p ^ 2) μ) →
    (∀ p : M, p ≠ m → frechet μ m < frechet μ p) →
    (∀ p : M, frechet (mixAt μ m κ) p =
      κ * dist p m ^ 2 + (1 - κ) * frechet μ p) ∧
    (∀ p : M, p ≠ m → frechet (mixAt μ m κ) m < frechet (mixAt μ m κ) p) ∧
    frechet (mixAt μ m κ) m = (1 - κ) * frechet μ m := by
  sorry

end OMA.S_arxiv_2103_00469
