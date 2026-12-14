import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Joint tail bound for Brownian motion

Source: https://mathoverflow.net/questions/453664
Credit: @yhay81

The question asks for sharp upper bounds on the joint tail probability
`P[B_{t₁} ≥ g₁, ..., B_{tₙ} ≥ gₙ]` of standard Brownian motion for strictly
increasing times `0 < R < t₁ < ... < tₙ` and levels `0 < R < g₁ < ... < gₙ`
(allowing `R` to be arbitrarily large), and proposes the upper bound

`(2π)^{-n/2} (∏ (t_{i+1} - t_i))^{-1/2} (t₁/g₁ · ∏ (t_{i+1}-t_i)/(g_{i+1}-g_i))^{-1}`
`· exp(-1/2 (g₁²/t₁ + ∑ (g_{i+1}-g_i)²/(t_{i+1}-t_i)))`.

We formalize the proposed inequality for `n = 2` using the independent Gaussian
increments `B_{t₁} ~ N(0, t₁)` and `B_{t₂} - B_{t₁} ~ N(0, t₂ - t₁)`.
-/

namespace OMA.S_mo_453664

open MeasureTheory ProbabilityTheory

/-- The proposed `n = 2` joint-tail upper bound for standard Brownian motion holds
for all sufficiently large `R < t₁ < t₂` and `R < g₁ < g₂`. -/
theorem main :
    ∃ R : ℝ, 0 < R ∧
      ∀ (t₁ t₂ g₁ g₂ : ℝ),
        R < t₁ → t₁ < t₂ → R < g₁ → g₁ < g₂ →
        (((gaussianReal 0 (Real.toNNReal t₁)).prod
            (gaussianReal 0 (Real.toNNReal (t₂ - t₁))))
          {p : ℝ × ℝ | g₁ ≤ p.1 ∧ g₂ ≤ p.1 + p.2}).toReal ≤
        (2 * Real.pi) ^ (-(1 : ℝ)) *
          (t₁ * (t₂ - t₁)) ^ (-(1 / 2 : ℝ)) *
          ((t₁ / g₁) * ((t₂ - t₁) / (g₂ - g₁)))⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * (g₁ ^ 2 / t₁ + (g₂ - g₁) ^ 2 / (t₂ - t₁))) := by
  sorry

end OMA.S_mo_453664
