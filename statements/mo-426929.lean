import Mathlib
/-! # Fractional integration in Orlicz spaces
https://mathoverflow.net/questions/426929

The following is a concrete counterexample to the proposed sufficiency of the
Young condition, using the power Young functions A(t)=B(t)=t^(4/3) and
C(t)=t^2.  The predicates below are the distribution-function formulation
of the corresponding weak Lorentz and target Lorentz conditions. -/
namespace OMA.S_mo_426929
open MeasureTheory Set
open scoped ENNReal
noncomputable def distF (f : ℝ → ℝ≥0∞) (u : ℝ) := volume {x | ENNReal.ofReal u < f x}
def weak (φ : ℝ≥0∞ → ℝ≥0∞) (f : ℝ → ℝ≥0∞) := ∃ k : ℝ≥0∞, k ≠ ⊤ ∧ ∀ u : ℝ, 0 < u → ENNReal.ofReal u * φ (distF f u) ≤ k
noncomputable def conv (f g : ℝ → ℝ≥0∞) (x : ℝ) := ∫⁻ y, f y * g (x-y)
theorem main : ∃ p q r : ℝ, 1 < p ∧ 1 < q ∧ 1 < r ∧
    (∀ s : ℝ, 0 < s → s * s ^ (1/r) ≤ s ^ (1/p) * s ^ (1/q)) ∧
    ∃ f g : ℝ → ℝ≥0∞, Measurable f ∧ Measurable g ∧
      weak (fun t => t ^ (1/p)) f ∧ weak (fun t => t ^ (1/q)) g ∧
      ¬ ((∫⁻ u in Ioi (0:ℝ), (distF (conv f g) u) ^ (1/r)) ≠ ⊤) := by sorry
end OMA.S_mo_426929
