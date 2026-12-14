import Mathlib

/-!
# Convergence of gPC expansions for random variables in the total variation distance

Source: https://mathoverflow.net/questions/337541
Credit: @marcusbuffett

With a uniform input on the unit interval and a two-valued step function,
every polynomial approximation stays at total variation distance at least
one half from the target law. This includes all polynomial-chaos partial sums
for that input, regardless of their mean-square convergence.
-/

namespace OMA.S_mo_337541

open MeasureTheory Set

/-- Uniform probability measure on the unit interval. -/
noncomputable def inputLaw : Measure ℝ := volume.restrict (Icc 0 1)

/-- Threshold at the midpoint of the support. -/
noncomputable def target (x : ℝ) : ℝ := if x < 1 / 2 then 0 else 1

theorem main :
    Measurable target ∧ IsProbabilityMeasure inputLaw ∧
      ∀ p : Polynomial ℝ, ∃ A : Set ℝ, MeasurableSet A ∧
        (1 / 2 : ℝ) ≤
          |(inputLaw.map target A).toReal -
            (inputLaw.map (fun x => p.eval x) A).toReal| := by
  sorry

end OMA.S_mo_337541
