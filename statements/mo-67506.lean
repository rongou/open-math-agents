import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Is there a probabilistic interpretation of Dedekind zeta functions?

Source: https://mathoverflow.net/questions/67506 (question body: the Smith–Diaconis Bernoulli
excursion limiting distribution function
`F(y) = (4 * π / y^3) * ∑_{j=1}^∞ j^2 * exp(-π * j^2 / y^2)` for `y > 0`).
Credit: @yhay81

For every `y > 0`, we state that the series `fun j : ℕ => (j : ℝ) ^ 2 * Real.exp (-Real.pi * (j : ℝ) ^ 2 / y ^ 2)`
is `Summable` (note that the `j = 0` term vanishes, so the sum over `ℕ` equals the sum over `j ≥ 1`),
and that `F(y) := (4 * Real.pi / y ^ 3) * ∑' j : ℕ, (j : ℝ) ^ 2 * Real.exp (-Real.pi * (j : ℝ) ^ 2 / y ^ 2)`
is strictly positive.

Not stated here: the Mellin transform identity `∫_0^∞ y^s F(dy) = 2 ξ(s)` or probabilistic
interpretations of Dedekind zeta functions.
-/

namespace OMA.S_mo_67506

theorem main :
    ∀ (y : ℝ), 0 < y →
      Summable (fun j : ℕ => (j : ℝ) ^ 2 * Real.exp (-Real.pi * (j : ℝ) ^ 2 / y ^ 2)) ∧
      0 < (4 * Real.pi / y ^ 3) *
        ∑' j : ℕ, (j : ℝ) ^ 2 * Real.exp (-Real.pi * (j : ℝ) ^ 2 / y ^ 2) := by
  sorry

end OMA.S_mo_67506
