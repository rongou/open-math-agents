import Mathlib

namespace OMA.S_mo_354645

/-- For real rank-one kernels with the stated integrability, the iterated
    integral and the integral of the composed kernel agree. This is the
    separable-kernel case of the composition question on the real line.
    Source: https://mathoverflow.net/questions/354645
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (a b c d f : ℝ → ℝ) (x : ℝ) (hdf : MeasureTheory.Integrable (fun y => d y * f y)) (hbc : MeasureTheory.Integrable (fun z => b z * c z)),
    (∫ z : ℝ, (a x * b z) * (∫ y : ℝ, (c z * d y) * f y)) =
      (∫ y : ℝ, (∫ z : ℝ, (a x * b z) * (c z * d y)) * f y) := by
  sorry

end OMA.S_mo_354645
