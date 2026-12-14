import OMAStatements.S_mo_416285
import Mathlib
open OMA.S_mo_416285 in
theorem OMA.solution : type_of% @OMA.S_mo_416285.main := by
  have dXX : MvPowerSeries.pderiv ℚ false X = 1 := MvPowerSeries.pderiv_X_self
  have dYY : MvPowerSeries.pderiv ℚ true Y = 1 := MvPowerSeries.pderiv_X_self
  have dXY : MvPowerSeries.pderiv ℚ true X = 0 := MvPowerSeries.pderiv_X_of_ne (by decide)
  have dYX : MvPowerSeries.pderiv ℚ false Y = 0 := MvPowerSeries.pderiv_X_of_ne (by decide)
  have cX : MvPowerSeries.constantCoeff X = 0 := MvPowerSeries.constantCoeff_X _
  have cY : MvPowerSeries.constantCoeff Y = 0 := MvPowerSeries.constantCoeff_X _
  have nX : X ≠ 0 := by
    intro h
    have := congrArg (MvPowerSeries.coeff (Finsupp.single false 1)) h
    simp [X, MvPowerSeries.coeff_X] at this
  have nY : Y ≠ 0 := by
    intro h
    have := congrArg (MvPowerSeries.coeff (Finsupp.single true 1)) h
    simp [Y, MvPowerSeries.coeff_X] at this
  have nU : ∀ f : S, MvPowerSeries.constantCoeff f = 0 → ¬ IsUnit f := by
    intro f hf hu
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hf] at hu
    exact not_isUnit_zero hu
  refine ⟨⟨nX, nU _ cX, ?_⟩, ⟨nY, nU _ cY, ?_⟩, ⟨mul_ne_zero nX nY, nU _ (by rw [map_mul, cX, zero_mul]), ?_⟩⟩
  · refine ⟨Y + X ^ 2, ?_⟩
    simp only [D, dXX, dXY]; ring
  · refine ⟨Y * (1 + Y), ?_⟩
    simp only [D, dYY, dYX]; ring
  · refine ⟨Y + X ^ 2 + Y * (1 + Y), ?_⟩
    simp only [D, Derivation.leibniz, dXX, dXY, dYY, dYX, smul_eq_mul]
    ring
