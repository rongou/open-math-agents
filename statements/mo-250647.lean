import Mathlib

namespace OMA.S_mo_250647

/-- For the `N = 2` square in MathOverflow 250647, the squared distance
between two independent uniform points has mean `1/3`: each coordinate
contributes the double integral below. This is a second-moment calculation,
not the expected distance or the higher-dimensional volume asked for.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    2 * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (x - y)^2) = (1 : ℝ)/3 := by
  sorry

end OMA.S_mo_250647