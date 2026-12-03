import Mathlib

namespace OMA.S_mo_457020

/-- A boundary obstruction relevant to MathOverflow 457020: no polynomial
weight in the radius makes the indicated radial integral finite near `r=1`.
This is the radial calculation for the square of the smooth profile
`(1-r²)⁻¹ᐟ²`; membership of that profile in the negative Sobolev space
and the two-dimensional polar-coordinate identity are not formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ k : ℕ,
    ¬ IntervalIntegrable (fun r : ℝ => r^(2*k+1)/(1-r^2))
      MeasureTheory.volume (1/2) 1 := by
  sorry

end OMA.S_mo_457020