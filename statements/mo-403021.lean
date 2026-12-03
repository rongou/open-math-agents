import Mathlib

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_403021

/-- https://mathoverflow.net/questions/403021
An almost-everywhere limit of functions sharing an essential bound C inherits
that bound. Applied to a sequence of time slices converging almost everywhere
to initial data, this is a necessary condition for a uniform spacetime bound.
The heat equation and convergence of its solutions are not formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (C : ℝ),
    (∀ n, ∀ᵐ x ∂μ, |f n x| ≤ C) →
    (∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    ∀ᵐ x ∂μ, |g x| ≤ C := by
  sorry

end OMA.S_mo_403021