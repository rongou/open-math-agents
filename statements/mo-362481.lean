import Mathlib

/-! # How does one define the gradient of a Markov semigroup?
Source: https://mathoverflow.net/questions/362481

The proposed implication tested here is that the Markov semigroup assumptions alone justify a classical spatial Fréchet derivative of the transition expectation on bounded Lipschitz differentiable test functions. It already fails on the real line.
-/
namespace OMA.S_mo_362481
open ProbabilityTheory MeasureTheory
open scoped NNReal

theorem main : ∀ (P : ℝ≥0 → Kernel ℝ ℝ), (∀ t, IsMarkovKernel (P t)) →
    P 0 = Kernel.id → (∀ s t, P (s+t) = (P s).comp (P t)) →
    ∀ (φ : ℝ → ℝ), (∃ C : ℝ, ∀ x, |φ x| ≤ C) → (∃ L, LipschitzWith L φ) →
    Differentiable ℝ φ → ∀ t : ℝ≥0, 0 < t →
    Differentiable ℝ (fun x => ∫ y, φ y ∂(P t x)) := by sorry
end OMA.S_mo_362481
