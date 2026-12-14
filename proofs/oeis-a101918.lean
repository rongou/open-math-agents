import OMAStatements.S_oeis_a101918

open PowerSeries OMA.S_oeis_a101918 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a101918.main) := by
  intro h
  have t := congrArg (coeff 74) h
  simp [mul_add,series,coeff_mul_X_pow',coeff_succ_mul_X] at t
  revert t
  decide +kernel
