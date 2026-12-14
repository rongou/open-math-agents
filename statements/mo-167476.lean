import Mathlib

/-!
# Hilbert Schmidt Operators and the Conditional Expectation Operator

Source: https://mathoverflow.net/questions/167476
Credit: @marcusbuffett

For additive Gaussian measurement error, bounded support of the latent
law guarantees the Hilbert–Schmidt condition. After cancellation of
one marginal density, the squared kernel is bounded by an integrable
Gaussian envelope uniformly over the latent support.
-/

open MeasureTheory

namespace OMA.S_mo_167476

noncomputable def noise (a c t : ℝ) : ℝ := c * Real.exp (-(a * t ^ 2))

noncomputable def marginal (ν : Measure ℝ) (a c w : ℝ) : ℝ :=
  ∫ x, noise a c (w - x) ∂ν

theorem main : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (M a c : ℝ),
    0 < a → 0 < c → (∀ᵐ x ∂ν, |x| ≤ M) →
    Integrable (fun w ↦ ∫ x, (noise a c (w - x) / marginal ν a c w) ^ 2 *
      marginal ν a c w ∂ν) volume := by
  sorry

end OMA.S_mo_167476
