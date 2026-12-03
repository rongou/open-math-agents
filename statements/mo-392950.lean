import Mathlib
/-! # Link between Fokker-Planck equation and Feynman-Kac formula
https://mathoverflow.net/questions/392950 -/
namespace OMA.S_mo_392950
open MeasureTheory
noncomputable def D (σ : ℝ → ℝ → ℝ) (t x : ℝ) := σ t x ^ 2 / 2
noncomputable def dt (p : ℝ → ℝ → ℝ) (t x : ℝ) := deriv (fun s => p s x) t
noncomputable def fp (μ σ p : ℝ → ℝ → ℝ) (t x : ℝ) := -deriv (fun y => μ t y * p t y) x + deriv (deriv (fun y => D σ t y * p t y)) x
theorem main : ∀ (μ σ p : ℝ → ℝ → ℝ), (∀ t, ContDiff ℝ 2 (μ t) ∧ ContDiff ℝ 2 (σ t) ∧ ContDiff ℝ 2 (p t)) → (∀ x, ContDiff ℝ 1 (fun t => p t x)) → (∀ t x, 0 < σ t x ∧ 0 < p t x) → (∀ t, (∫ x, p t x) = 1) → (∀ t x, dt p t x = fp μ σ p t x) → ∀ t x, dt p t x + (μ t x - deriv (D σ t) x) * deriv (p t) x + (deriv (μ t) x - deriv (deriv (D σ t)) x / 2) * p t x - D σ t x / 2 * deriv (deriv (p t)) x = 0 := by sorry
end OMA.S_mo_392950
