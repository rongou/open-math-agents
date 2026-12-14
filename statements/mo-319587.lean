import Mathlib

/-!
# What tools from functional analysis are relevant to investigating this operator?

Source: https://mathoverflow.net/questions/319587
Credit: @marcusbuffett

The local oscillation index of a sequence of continuous real functions is
upper semicontinuous as an extended nonnegative real function. Its zero
set is exactly the set of points of equicontinuity of the sequence.
-/

namespace OMA.S_mo_319587

open scoped ENNReal

noncomputable def ballOscillation (f : ℕ → C(ℝ, ℝ)) (x r : ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ y : Metric.ball x r, ⨆ z : Metric.ball x r, edist (f n y) (f n z)

noncomputable def localOscillation (f : ℕ → C(ℝ, ℝ)) (x : ℝ) : ℝ≥0∞ :=
  ⨅ r : {r : ℝ // 0 < r}, ballOscillation f x r

theorem main :
  ∀ f : ℕ → C(ℝ, ℝ), UpperSemicontinuous (localOscillation f) ∧
    ∀ x, localOscillation f x = 0 ↔ EquicontinuousAt (fun n y => f n y) x := by
  sorry

end OMA.S_mo_319587
