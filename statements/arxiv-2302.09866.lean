import Mathlib

/-!
# Hoeffding's bound for a centered bounded random variable

Florent Barret and Niccolo Torri, *Hydrodynamic limit of the Schelling model
with spontaneous Glauber and Kawasaki dynamics*, Lemma A.4.
https://arxiv.org/abs/2302.09866

A real random variable supported on the interval from a to b is sub-Gaussian
after subtracting its mean. Its variance parameter is the square of the
length of the interval divided by four.
-/

namespace OMA.S_arxiv_2302_09866

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ) (_ : AEMeasurable X μ) (a b : ℝ),
    (∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) →
    HasSubgaussianMGF (fun ω ↦ X ω - ∫ x, X x ∂μ)
      ⟨(b - a) ^ 2 / 4, by positivity⟩ μ := by
  sorry

end OMA.S_arxiv_2302_09866
