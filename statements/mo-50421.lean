import Mathlib

/-!
MathOverflow question 50421: "From power series to differential equations"
Question URL: https://mathoverflow.net/questions/50421
Answer URL: https://mathoverflow.net/a/50433
Attribution: Formalized from MathOverflow #50421 and its top answer, proving that the set of
real power series converging on (-1, 1) is uncountable, so no countable family of differential
equations can characterize every convergent real power series.
-/

namespace OMA.S_mo_50421

theorem main :
    ¬ ({a : ℕ → ℝ | ∀ x : ℝ, |x| < 1 → Summable (fun n => a n * x ^ n)}).Countable := by
  sorry

end OMA.S_mo_50421
