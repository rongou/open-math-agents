import OMAStatements.S_oeis_a110320

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a110320.main := by
  intro S A B C _ _ hA hB hC n _
  have series : A * X^2 + A * X^2 + C * X = B - (1 + 1) := by
    linear_combination C * hA - C * hB + (B - 2 * X^2 * A - 2) * hC
  have h := congrArg (coeff (n+2)) series
  simp [coeff_mul_X_pow', coeff_one] at h
  linarith
