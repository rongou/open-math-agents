import OMAStatements.S_oeis_a278664
open OMA.S_oeis_a278664 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a278664.main) := by
  rintro ⟨hX, h⟩
  generalize a = f at h hX
  have := congrArg (coeff 10) h
  rw [show ∀ S : ℤ⟦X⟧, S * ((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 + 100 * X ^ 2)) =
      S + X * S * C (-1) + X ^ 4 * S * C (-10000) + X ^ 5 * S * C 10000 from fun S => by simp; ring] at this
  simp only [← map_ofNat (C (R := ℤ)), map_add, map_sub, coeff_mul_C, coeff_X_pow_mul',
    coeff_X_pow, coeff_mk, coeff_C_mul, coeff_X, coeff_one] at this
  have := hX 10 (by norm_num)
  norm_num at *
  omega
