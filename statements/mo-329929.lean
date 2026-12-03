import Mathlib

namespace OMA.S_mo_329929

/-- When the coefficient `c` in MathOverflow 329929 is allowed to vanish,
zero velocity and zero forcing leave the pressure gradient unrestricted.
The following normalized, time-independent pressures on the unit square
have arbitrarily large positive `x`-derivative while `c ∇p = 0`. This is
an obstruction to pressure-gradient estimates without a nondegeneracy
assumption on `c`; velocity-only estimates are not addressed.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ M : ℝ, 0 ≤ M → ∃ p : ℝ → ℝ → ℝ,
    p 0 0 = 0 ∧
    (∀ x y, HasDerivAt (fun z => p z y) (M+1) x ∧
      HasDerivAt (fun z => p x z) 0 y ∧ (0 : ℝ)*(M+1) = 0) ∧
    (∫ _ in (0 : ℝ)..1, |M+1|) > M := by
  sorry

end OMA.S_mo_329929