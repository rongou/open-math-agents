import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Explicit formula for the modified Bessel function `K_{1/2}(z)`

Source: https://mathoverflow.net/questions/453792 (question body).

The question defines the modified Bessel function of the second kind (for `n = 1`) as
`K_ν(z) = (1/2) ∫_0^∞ exp(-(y + y⁻¹) z / 2) y^{ν - 1} dy` for `z > 0`, and states the closed-form
identity `K_{1/2}(z) = √(π / (2 z)) exp(-z)`. We state this integral identity directly over
`Set.Ioi (0 : ℝ)` with respect to Lebesgue measure.

Credit: @yhay81

Not stated here: the matrix-argument Bessel functions `K_ν^{(n)}(z)` for `n ≥ 2` or Herz's
formula for `K_{1/2}^{(2)}(z)`.
-/

namespace OMA.S_mo_453792

open MeasureTheory

theorem main :
    ∀ z : ℝ, 0 < z →
      (1 / 2 : ℝ) * ∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-(y + y⁻¹) * z / 2) * y ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (Real.pi / (2 * z)) * Real.exp (-z) := by
  sorry

end OMA.S_mo_453792
