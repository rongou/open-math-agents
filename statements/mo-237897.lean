import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Expected value and variance of a stochastic process

Source: https://mathoverflow.net/questions/237897, the paragraph added to the question body.
For `dv_t = (a - b e^{α v_t}) dt + σ dW_t` with `a ∈ ℝ`, `b > 0`, `σ > 0`, `α > 0`, the asker
puts `V_t = e^{2 v_t}` and writes that, by Itô's lemma,
`V_t = V_0 exp(2at + 2σW_t) / (1 + α b V_0^{α/2} ∫_0^t exp(α(as + σW_s)) ds)^{α/2}`.
That closed formula is the statement here.
Credit: @yhay81

Conventions. The noise is additive, so the equation is the pathwise integral equation
`v_t = v_0 + ∫_0^t (a - b e^{α v_s}) ds + σ W_t`; it is stated for every continuous driving
path `w` with `w 0 = 0` in place of `t ↦ W_t`, and every continuous solution `v`. Powers with
real exponents are `Real.rpow`.

Not stated here: the question's request for the mean and variance of `v_t`, and the corrected
formula (with exponent `2/α`, which agrees with the asker's only when `α = 2`).
-/

namespace OMA.S_mo_237897

/-- The asker's closed formula for `e^{2 v_t}`, for every continuous solution of the
pathwise integral equation driven by a continuous path `w` with `w 0 = 0`. -/
theorem main :
    ∀ (a b σ α v₀ : ℝ), 0 < b → 0 < σ → 0 < α →
      ∀ w v : ℝ → ℝ, Continuous w → w 0 = 0 → Continuous v →
        (∀ t, 0 ≤ t → v t = v₀ + (∫ s in (0 : ℝ)..t, (a - b * Real.exp (α * v s))) + σ * w t) →
        ∀ t, 0 ≤ t →
          Real.exp (2 * v t) =
            Real.exp (2 * v₀) * Real.exp (2 * a * t + 2 * σ * w t) /
              (1 + α * b * Real.exp (2 * v₀) ^ (α / 2) *
                ∫ s in (0 : ℝ)..t, Real.exp (α * (a * s + σ * w s))) ^ (α / 2) := by
  sorry

end OMA.S_mo_237897
