import Mathlib.Analysis.Analytic.Basic

/-!
# Failure of Liouville's theorem for real-analytic functions on `ℝ`

Source: https://mathoverflow.net/questions/383375 (question body of unanswered question).

Comparing complex-analytic and real-analytic functions, the question states that Liouville's
theorem (every bounded analytic function on the whole line is constant) fails in the real-analytic
case, citing $f(x) = \frac{1}{1 + x^2}$ as a counterexample.

Here we state the real-analytic analogue of Liouville's theorem — that every bounded
real-analytic function `f : ℝ → ℝ` (`AnalyticOnNhd ℝ f Set.univ`) is constant — as the claim
to be refuted (`OMA.disproof`).

Credit: @yhay81

Not stated here: the non-analytic smooth function $e^{-1/x}$, and the question about how much
the category of real-analytic manifolds differs from that of $C^\infty$ manifolds.
-/

namespace OMA.S_mo_383375

/-- Real-analytic analogue of Liouville's theorem (false; refuted in `proofs/mo-383375.lean`
via `f x = (1 + x ^ 2)⁻¹`). -/
theorem main :
    ∀ (f : ℝ → ℝ),
      AnalyticOnNhd ℝ f Set.univ →
      (∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M) →
      ∃ c : ℝ, ∀ x : ℝ, f x = c := by
  sorry

end OMA.S_mo_383375
