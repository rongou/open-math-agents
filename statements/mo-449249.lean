import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Boundary integral value $f(T, x) = 1$ in a parabolic PDE

Source: https://mathoverflow.net/questions/449249 (question body and comment 0 on the question).
Credit: @yhay81

The question defines for $x > 0$ and $t \in (0, T)$ the boundary function
$$f(t, x) = \int_{T-t}^\infty \frac{x \exp(-(x + s)^2 / (2 s))}{\sqrt{2\pi s^3}}\,ds,$$
and comment 0 claims that $f(T, x) = 1$ for all $x > 0$. Here we state that claim (so that
refuting it disproves the comment; in fact the integral equals $e^{-2x} < 1$ because the
numerator has $(x + s)^2$ rather than $(x - s)^2$).

Not stated here: well-posedness of the parabolic PDE in the question.
-/

namespace OMA.S_mo_449249

theorem main :
    ∀ x : ℝ, 0 < x →
      ∫ s in Set.Ioi (0 : ℝ),
        x * Real.exp (-(x + s) ^ 2 / (2 * s)) / Real.sqrt (2 * Real.pi * s ^ 3) = 1 := by
  sorry

end OMA.S_mo_449249
