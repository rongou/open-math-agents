import Mathlib

namespace OMA.S_mo_488766

/-- Closed-form elementary antiderivative of `(1 - s^2) / ((a - s)^2 * (b - s))^(3/2)`
for `s < b < a`, as given in the MathOverflow answer to `mo-488766`. -/
noncomputable def antideriv (a b s : ℝ) : ℝ :=
  (a ^ 2 - 8 * a * b - 8 * b ^ 2 + 15) * Real.arctan (Real.sqrt (b - s) / Real.sqrt (a - b)) /
      (4 * (a - b) ^ 3 * Real.sqrt (a - b)) +
    (a ^ 3 * (b - s) + a ^ 2 * ((2 * b - s) * (7 * b + s) - 8) +
        a * (b * (8 * s * (s - 3 * b) - 9) + 25 * s) +
        (8 * b ^ 2 - 15) * s ^ 2 + 2 * b ^ 2 + 5 * b * s) /
      (4 * (b - a) ^ 3 * (a - s) ^ 2 * Real.sqrt (b - s))

/-- The closed-form expression `antideriv a b` is an antiderivative of
`(1 - s^2) / ((a - s)^3 * (b - s) * sqrt (b - s))` on `s < b < a`. -/
theorem main :
    ∀ (a b s : ℝ), s < b → b < a →
      HasDerivAt (antideriv a b)
        ((1 - s ^ 2) / ((a - s) ^ 3 * (b - s) * Real.sqrt (b - s))) s := by
  sorry

end OMA.S_mo_488766
