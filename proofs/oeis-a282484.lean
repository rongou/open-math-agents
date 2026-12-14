import OMAStatements.S_oeis_a282484
open OMA.S_oeis_a282484 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282484.main) := by
  rintro ⟨hX, h⟩
  generalize a = f at h hX
  have := congrArg (coeff 10) h
  rw [show ∀ S : ℤ⟦X⟧, S * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + 4 * X ^ 2)) =
      S + X ^ 2 * S * C (-1) + X ^ 4 * S * C (-16) + X ^ 6 * S * C 16 from fun S => by simp; ring] at this
  simp only [← map_ofNat (C (R := ℤ)), map_add, map_sub, coeff_mul_C, coeff_X_pow_mul',
    coeff_X_pow, coeff_mk, coeff_C_mul, coeff_X, coeff_one] at this
  have := hX 10 (by norm_num)
  norm_num at *
  omega
