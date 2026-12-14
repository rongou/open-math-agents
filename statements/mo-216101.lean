import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Data.Real.Sqrt

/-!
# Reduction of a 2-Brownian-motion scalar SDE to Nakao's 1-BM regularity hypotheses

Source: https://mathoverflow.net/questions/216101
Credit: @yhay81

The question considers the scalar SDE
`dX = μ(X) dt + σ₁(X) dB₁ + σ₂(X) dB₂`
with two independent Brownian motions `B₁, B₂`, where `σ₁, σ₂` are bounded between
constants `0 < c₁ ≤ c₂` and have bounded variation, and asks whether Nakao's
one-Brownian-motion condition (strictly positive lower bound + bounded variation
of the diffusion coefficient) extends to this two-Brownian-motion setting.

Setting the effective scalar diffusion coefficient `σ(x) = √(σ₁(x)² + σ₂(x)²)`,
we prove that:
1. `σ` is uniformly bounded away from `0` and bounded above: `√2 * c₁ ≤ σ(x) ≤ √2 * c₂`,
2. `σ` has bounded variation on `s` (with `eVariationOn σ s ≤ eVariationOn σ₁ s + eVariationOn σ₂ s`),
3. `(σ₁(x) / σ(x))² + (σ₂(x) / σ(x))² = 1` for all `x`, so the combined noise has unit
   quadratic variation.
-/

namespace OMA.S_mo_216101

/-- For scalar diffusion coefficients `σ₁, σ₂` bounded in `[c₁, c₂]` (`0 < c₁`) and of
bounded variation on `s`, the effective 1-BM diffusion `σ(x) = √(σ₁(x)² + σ₂(x)²)`
satisfies Nakao's uniform positivity and bounded-variation hypotheses and normalizes
the combined Brownian noise to unit quadratic variation. -/
theorem main :
    ∀ (c₁ c₂ : ℝ) (s : Set ℝ) (σ₁ σ₂ : ℝ → ℝ),
      0 < c₁ →
      (∀ x, c₁ ≤ σ₁ x ∧ σ₁ x ≤ c₂) →
      (∀ x, c₁ ≤ σ₂ x ∧ σ₂ x ≤ c₂) →
      BoundedVariationOn σ₁ s →
      BoundedVariationOn σ₂ s →
      let σ : ℝ → ℝ := fun x => Real.sqrt (σ₁ x ^ 2 + σ₂ x ^ 2)
      (∀ x, Real.sqrt 2 * c₁ ≤ σ x ∧ σ x ≤ Real.sqrt 2 * c₂) ∧
      BoundedVariationOn σ s ∧
      (∀ x, (σ₁ x / σ x) ^ 2 + (σ₂ x / σ x) ^ 2 = 1) := by
  sorry

end OMA.S_mo_216101
