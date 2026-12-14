import Mathlib

namespace OMA.S_mo_142818

/-- Elliptic integral with singularities (https://mathoverflow.net/questions/142818).
The displayed formula does not give an ordinary real improper integral: on an
open subinterval of the range, its denominator has no real square root. -/
theorem main :
    ∃ a b : ℝ, 4 < a ∧ a < b ∧
      ∀ x ∈ Set.Ioo a b, ¬ ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = x ^ 3 - 112 * x + 400 := by
  sorry

end OMA.S_mo_142818
