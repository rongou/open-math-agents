import OMAStatements.S_oeis_a227589

open OMA.S_oeis_a227589 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227589.main) := by
  rintro ⟨-, -, h3⟩
  have h := congrArg (coeff 0) h3
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul] at h
  simp at h
  have hpos : (0 : ℤ) ≤ (a 0 : ℤ) := by positivity
  linarith
