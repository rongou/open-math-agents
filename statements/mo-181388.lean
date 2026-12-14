import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# $L^p$ estimates for Ornstein–Uhlenbeck: what is known beyond hypercontractivity?

Source: https://mathoverflow.net/questions/181388
Credit: @yhay81

For the Ornstein–Uhlenbeck semigroup `U_ρ` (`ρ ∈ (0, 1]`) on Gaussian space and the maximal
integrability exponent `Q(ρ) := sup { q | U_ρ f ∈ L^q }`, hypercontractivity implies that
`ρ ↦ ρ² (Q(ρ) - 1)` is decreasing on `(0, 1]`. The question asks what constraints this imposes
on `Q` on a segment `[ρ₀, 1]` given `Q(ρ₀)` and `Q(1)`, and whether other constraints exist.

We formalize:
1. The exact two-sided hypercontractivity sandwich on `[ρ₀, 1]`: if `ρ ↦ ρ² (Q(ρ) - 1)` is
   antitone on `(0, 1]`, then for all `0 < ρ₀ ≤ ρ ≤ 1`,
   `1 + (Q(1) - 1) / ρ² ≤ Q(ρ) ≤ 1 + (ρ₀² / ρ²) * (Q(ρ₀) - 1)`.
2. Exact sharpness via the Gaussian test family `f_α(x) = exp(α x²)` (`0 < α < 1/2`):
   Mehler's formula gives
   `(U_ρ f_α)(x) = (1 / √(1 - 2α(1 - ρ²))) * exp(α ρ² x² / (1 - 2α(1 - ρ²)))`,
   whose critical Gaussian `L^q` integrability threshold `Q_α(ρ) = 1 + (1 - 2α) / (2α ρ²)`
   satisfies `ρ² (Q_α(ρ) - 1) = (1 - 2α) / (2α)` identically, attaining equality in the
   hypercontractivity bound for all `ρ ∈ (0, 1]`.
-/

namespace OMA.S_mo_181388

open MeasureTheory Set

theorem main :
    (∀ (Q : ℝ → ℝ) (ρ₀ ρ : ℝ),
      AntitoneOn (fun r : ℝ => r ^ 2 * (Q r - 1)) (Ioc (0 : ℝ) 1) →
      0 < ρ₀ → ρ₀ ≤ ρ → ρ ≤ 1 →
      1 + (Q 1 - 1) / ρ ^ 2 ≤ Q ρ ∧ Q ρ ≤ 1 + (ρ₀ ^ 2 / ρ ^ 2) * (Q ρ₀ - 1)) ∧
    (∀ (α ρ x : ℝ),
      0 < α → α < 1 / 2 → 0 < ρ → ρ ≤ 1 →
      (1 / Real.sqrt (2 * Real.pi)) *
          (∫ y : ℝ, Real.exp (α * (ρ * x + Real.sqrt (1 - ρ ^ 2) * y) ^ 2) *
            Real.exp (-(y ^ 2) / 2)) =
        (1 / Real.sqrt (1 - 2 * α * (1 - ρ ^ 2))) *
          Real.exp (α * ρ ^ 2 * x ^ 2 / (1 - 2 * α * (1 - ρ ^ 2))) ∧
      ∀ q : ℝ,
        q * (α * ρ ^ 2 / (1 - 2 * α * (1 - ρ ^ 2))) < 1 / 2 ↔
          q < 1 + (1 - 2 * α) / (2 * α * ρ ^ 2)) := by
  sorry

end OMA.S_mo_181388
