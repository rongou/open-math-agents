import OMAStatements.S_mo_124035
open PowerSeries OMA.S_mo_124035

theorem OMA.solution : type_of% @OMA.S_mo_124035.main := by
  refine ⟨fun v _ n => ?_, ⟨![-1, 1], ![-1, 1], by norm_num [varianceTwo]⟩⟩
  have h : linearMomentSeries v = C (v ^ 2) * (X ^ 3 * momentSeries v) := by
    ext (_|_|_|n) <;> simp [linearMomentSeries, momentSeries, gaussianMoment, coeff_C_mul, coeff_X_pow_mul', Nat.factorial_succ, -map_pow]
    field_simp; ring
  rw [linearCumulant, h, mul_assoc, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp [momentSeries, gaussianMoment]), mul_one, coeff_C_mul, coeff_X_pow]
  split_ifs with h <;> simp [h]; norm_num
