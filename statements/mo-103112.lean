import Mathlib
/-! # A fundamental theorem for the Fourier-defined Riesz derivative
https://mathoverflow.net/questions/103112 -/
namespace OMA.S_mo_103112
open MeasureTheory
open scoped FourierTransform
noncomputable def symbol (β q : ℝ) : ℂ := (|q| ^ (2 * β) : ℝ)
noncomputable def riesz (β : ℝ) (f : ℝ → ℂ) : ℝ → ℂ := 𝓕⁻ (fun q => -(symbol β q * 𝓕 f q))
noncomputable def potential (β : ℝ) (g : ℝ → ℂ) : ℝ → ℂ := 𝓕⁻ (fun q => 𝓕 g q / symbol β q)
noncomputable def intervalOp (β a b : ℝ) (g : ℝ → ℂ) : ℂ := potential β g b - potential β g a
theorem main : ∀ (β : ℝ), 0 < β → ∀ f : ℝ → ℂ, Continuous f → Integrable f → Continuous (𝓕 f) → Integrable (𝓕 f) → Integrable (fun q => -(symbol β q * 𝓕 f q)) → Integrable (riesz β f) → (∀ x, -potential β (riesz β f) x = f x) ∧ (∀ a b, -intervalOp β a b (riesz β f) = f b - f a) := by sorry
end OMA.S_mo_103112
