import Mathlib

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_111229

/-- https://mathoverflow.net/questions/111229
Almost-everywhere convergence of finite real-valued functions implies that,
for almost every point, the sequence is bounded by a constant depending on
that point. This does not assert a bound uniform in x and does not address the
exceptional-set boundary question.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ),
    (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ n, |f n x| ≤ C := by
  sorry

end OMA.S_mo_111229