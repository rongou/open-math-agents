import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Spectral boundedness H^s → H^{s - 2α} and Balakrishnan scaling for (-Δ_g)^α

Source: https://mathoverflow.net/questions/443885

The asker defines the fractional Laplace-Beltrami operator `(-Δ_g)^α` (`α ∈ (0, 1)`) via the
Balakrishnan heat-semigroup formula
`(-Δ_g)^α u = (1 / Γ(-α)) ∫_0^∞ t^{-α - 1} (e^{t Δ_g} u - u) dt`
and asks why it extends continuously to a bounded operator `H^s → H^{s - 2α}` for all `s ∈ ℝ`.

On the spectral representation of the nonnegative self-adjoint operator `-Δ_g` (a measure space
`(Ω, μ)` with spectral multiplier `lam : Ω → ℝ≥0`):
1. Balakrishnan scaling identity: on every spectral mode `λ ≥ 0`,
   `∫ t in Set.Ioi (0 : ℝ), t ^ (-α - 1) * (Real.exp (-t * λ) - 1) = λ ^ α * ∫ u in Set.Ioi (0 : ℝ), u ^ (-α - 1) * (Real.exp (-u) - 1)`.
2. Spectral `H^s → H^{s - 2α}` boundedness for ALL `s ∈ ℝ` and `α ∈ (0, 1)`:
   pointwise `(1 + λ)^{s - 2α} (λ^α)² ≤ (1 + λ)^s`, and consequently for every `u ∈ H^s(Ω, μ)`,
   `∫ ω, (1 + lam ω)^{s - 2α} ((lam ω)^α * u ω)² ∂μ ≤ ∫ ω, (1 + lam ω)^s (u ω)² ∂μ`
   (operator norm `≤ 1` for all `s ∈ ℝ`).

Credit: @yhay81

Not stated: functional calculus / spectral theorem for `-Δ_g` on `(ℝ³, g)` or equivalence of
spectral Sobolev spaces with standard `H^s(ℝ³)`.
-/

namespace OMA.S_mo_443885

open MeasureTheory

theorem main :
    (∀ (α lam : ℝ), 0 < α → α < 1 → 0 ≤ lam →
      (∫ t in Set.Ioi (0 : ℝ), t ^ (-α - 1) * (Real.exp (-t * lam) - 1)) =
        lam ^ α * ∫ u in Set.Ioi (0 : ℝ), u ^ (-α - 1) * (Real.exp (-u) - 1)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (α s : ℝ) (lam u : Ω → ℝ),
      0 < α → α < 1 →
      (∀ ω, 0 ≤ lam ω) →
      Integrable (fun ω => (1 + lam ω) ^ (s - 2 * α) * ((lam ω) ^ α * u ω) ^ 2) μ →
      Integrable (fun ω => (1 + lam ω) ^ s * (u ω) ^ 2) μ →
      (∫ ω, (1 + lam ω) ^ (s - 2 * α) * ((lam ω) ^ α * u ω) ^ 2 ∂μ) ≤
        ∫ ω, (1 + lam ω) ^ s * (u ω) ^ 2 ∂μ) := by
  sorry

end OMA.S_mo_443885
