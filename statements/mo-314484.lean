import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integration on a family of differential forms

Source: https://mathoverflow.net/questions/314484
Credit: @yhay81

For a parameterized family of differential `k`-forms `ω_t` on a smooth manifold `X`
(indexed by `t` in a measure space `(E, μ)` of finite measure), the comments explain
that in local coordinates `x ∈ ℝ^n` each `ω_t(x)` lies in the finite-dimensional
Banach space `⋀^k (ℝ^n)* = ContinuousAlternatingMap ℝ (Fin n → ℝ) ℝ (Fin k)`, so one
can define the average form pointwise as `ω̄(x) = c • ∫ t, ω t x ∂μ` (with `c = (μ E)⁻¹`).

We prove both key properties of this pointwise average:
1. Commutation with evaluation on tangent vectors: for any `k`-tuple of vectors
   `v : Fin k → (Fin n → ℝ)`, evaluating the averaged form `ω̄(x)` on `v` equals the
   average of the real-valued evaluations `c * ∫ t, ω t x v ∂μ`.
2. Differentiability under the integral sign: if `x ↦ ω t x` is differentiable on a
   neighborhood `s ∈ nhds x₀` with derivative `ω' t x` uniformly dominated by an
   integrable bound on `(E, μ)`, then the averaged `k`-form `ω̄` is differentiable at `x₀`
   with Fréchet derivative `c • ∫ t, ω' t x₀ ∂μ`.
-/

open MeasureTheory

namespace OMA.S_mo_314484

/-- Pointwise Bochner average of a family of differential `k`-forms in local coordinates
on `ℝ^n`, commuting with vector evaluation and differentiation under the integral sign. -/
theorem main :
    ∀ {E : Type*} [MeasurableSpace E] (μ : Measure E)
      {n k : ℕ}
      (ω : E → (Fin n → ℝ) → ContinuousAlternatingMap ℝ (Fin n → ℝ) ℝ (Fin k))
      (ω' : E → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ContinuousAlternatingMap ℝ (Fin n → ℝ) ℝ (Fin k))
      (bound : E → ℝ) (c : ℝ) (x₀ : Fin n → ℝ) (s : Set (Fin n → ℝ)),
      s ∈ nhds x₀ →
      (∀ᶠ x in nhds x₀, AEStronglyMeasurable (fun t => ω t x) μ) →
      Integrable (fun t => ω t x₀) μ →
      AEStronglyMeasurable (fun t => ω' t x₀) μ →
      (∀ᵐ t ∂μ, ∀ x ∈ s, ‖ω' t x‖ ≤ bound t) →
      Integrable bound μ →
      (∀ᵐ t ∂μ, ∀ x ∈ s, HasFDerivAt (fun y => ω t y) (ω' t x) x) →
      (∀ v : Fin k → (Fin n → ℝ),
        (c • ∫ t, ω t x₀ ∂μ) v = c * ∫ t, ω t x₀ v ∂μ) ∧
      HasFDerivAt (fun x => c • ∫ t, ω t x ∂μ) (c • ∫ t, ω' t x₀ ∂μ) x₀ := by
  sorry

end OMA.S_mo_314484
