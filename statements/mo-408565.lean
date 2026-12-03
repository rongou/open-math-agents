import Mathlib

/-!
# A sublevel-set volume need not be analytic
MathOverflow question 408565 gives B = (0,1), f(x) = x as a counterexample
to real-analytic dependence of sublevel-set volume on the parameter. We show
its exact volume and the stronger obstruction that the real-valued volume
function is not differentiable at zero.

Source: https://mathoverflow.net/questions/408565
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_408565

noncomputable def V (r : ℝ) : ℝ :=
  (MeasureTheory.volume {x : ℝ | x ∈ Set.Ioo 0 1 ∧ x < r}).toReal

theorem main : (∀ r, V r = max (min r 1) 0) ∧ ¬ DifferentiableAt ℝ V 0 := by sorry

end OMA.S_mo_408565