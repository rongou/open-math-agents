import Mathlib

/-!
# Three formal solutions of a two-variable vector field
MathOverflow question 416285 asks for solutions of D F ≡ 0 mod F for the
formal vector field D = X(Y+X²)∂X + Y²(1+Y)∂Y. Over the rational field we
exhibit the nonzero nonunits X, Y and XY as three solutions. We do not claim
to classify all formal solutions.

Source: https://mathoverflow.net/questions/416285
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_416285

abbrev S := MvPowerSeries Bool ℚ
noncomputable def X : S := MvPowerSeries.X false
noncomputable def Y : S := MvPowerSeries.X true
noncomputable def D (f : S) : S := X*(Y+X^2)*MvPowerSeries.pderiv ℚ false f + Y^2*(1+Y)*MvPowerSeries.pderiv ℚ true f
def Solution (f : S) : Prop := f ≠ 0 ∧ ¬ IsUnit f ∧ f ∣ D f

theorem main : Solution X ∧ Solution Y ∧ Solution (X*Y) := by sorry

end OMA.S_mo_416285