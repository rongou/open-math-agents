import Mathlib

/-! # An integral involving Levy process with no positive jumps
Source: https://mathoverflow.net/questions/365958

We state a counterexample already in the standard Brownian subcase of the
question. A density is only determined almost everywhere, and the displayed
limit is sensitive to its pointwise representative.
-/

open MeasureTheory ProbabilityTheory Set Filter

namespace OMA.S_mo_365958

theorem main :
    ∃ p : ℝ → ℝ → ℝ,
      (∀ t > 0, (∀ y, 0 ≤ p t y) ∧ Integrable (p t) ∧
        ∀ B : Set ℝ, MeasurableSet B →
          gaussianReal 0 (Real.toNNReal t) B = ENNReal.ofReal (∫ y in B, p t y)) ∧
      ∃ a > 0, ∃ t > 0,
        ¬ Tendsto (fun x : ℝ => ∫ s in (0 : ℝ)..t,
          a / s * p s a * p (t - s) (x - a))
          (nhdsWithin a (Iio a)) (nhds (p t a)) := by
  sorry

end OMA.S_mo_365958
