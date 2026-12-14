import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Reversed Heisenberg uncertainty inequality in the question body

Source: https://mathoverflow.net/questions/379951 (question body).

The question discusses forms of the uncertainty principle and states as its most famous
quantitative version:
  `‖∇u‖_{L²(ℝ^N)} ‖x u‖_{L²(ℝ^N)} ≲ ‖u‖_{L²(ℝ^N)}²`,
which reverses the direction of the Heisenberg uncertainty inequality.

Conventions: We formulate this stated upper bound in dimension `N = 1` for smooth compactly
supported functions `u : ℝ → ℝ` (`ContDiff ℝ (⊤ : ℕ∞) u` and `HasCompactSupport u`), with the
`L²` norms written via Bochner integrals against Lebesgue measure (`MeasureTheory.volume`) and
the `≲` relation written as existence of a universal constant `C : ℝ`.

Credit: @yhay81

Not stated here: higher dimensions `N ≥ 2` (which follow similarly), the true Heisenberg
inequality in the opposite direction, and the open-ended discussion of Sobolev embeddings and
alternative forms of the uncertainty principle.
-/

namespace OMA.S_mo_379951

open MeasureTheory

/-- The reversed uncertainty inequality stated in the question body, in dimension `N = 1`, for
smooth compactly supported functions `u : ℝ → ℝ`. -/
theorem main :
    ∃ C : ℝ, ∀ u : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
      Real.sqrt (∫ x : ℝ, (deriv u x) ^ 2) * Real.sqrt (∫ x : ℝ, (x * u x) ^ 2) ≤
        C * ∫ x : ℝ, (u x) ^ 2 := by
  sorry

end OMA.S_mo_379951
