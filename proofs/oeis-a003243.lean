import OMAStatements.S_oeis_a003243

-- DuYeon. The original counterexample was formalized by @ceejcake.
open PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003243.main) := by
  intro h
  have hc := congrArg (coeff 11) h
  simp only [mul_sub, mul_add, mul_one, ← mul_assoc,
    ← map_ofNat (C : ℤ →+* PowerSeries ℤ), map_add, map_sub,
    coeff_mul_X_pow', coeff_succ_mul_X, coeff_mul_C, coeff_mk, coeff_X_pow, coeff_C] at hc
  norm_num at hc
  exact absurd hc (by decide)
