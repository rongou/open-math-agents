import Mathlib

/-!
# Density of vanishing third differences in a nilsequence

Source: https://mathoverflow.net/questions/98736

This proposes an explicit value for the fixed-step limit in the question.
For s the fractional part of r√3, the two terms are the lengths of the
intervals where the three successive floor increments are all equal to
⌊r√3⌋ or all equal to ⌊r√3⌋ + 1, respectively.
-/

namespace OMA.S_mo_98736

open Filter
open scoped Topology

noncomputable def sequence (n : ℕ) : ℝ :=
  (n : ℝ) * Real.sqrt 2 * (⌊(n : ℝ) * Real.sqrt 3⌋ : ℝ)

noncomputable def thirdDifference (n r : ℕ) : ℝ :=
  sequence n - 3 * sequence (n + r) + 3 * sequence (n + 2 * r) -
    sequence (n + 3 * r)

noncomputable def proportion (r N : ℕ) : ℝ := by
  classical
  exact (((Finset.Icc 1 N).filter (fun n => thirdDifference n r = 0)).card : ℝ) / N

theorem main :
    ∀ r : ℕ, 0 < r →
      let s := Int.fract ((r : ℝ) * Real.sqrt 3)
      Tendsto (proportion r) atTop (𝓝 (max 0 (1 - 3 * s) + max 0 (3 * s - 2))) := by
  sorry

end OMA.S_mo_98736
