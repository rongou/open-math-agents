import OMAStatements.S_oeis_a365847

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a365847.main := by
  intro A B hA hB
  have hA : A * (1 - X * A) ^ 4 = (1 + X * A) ^ 4 :=
    mul_left_cancel₀ (X_ne_zero (R := ℚ)) (by rw [← mul_assoc]; exact hA)
  have hC : B ^ 4 * (1 - X * B ^ 4) ^ 4 = (1 + X * B ^ 4) ^ 4 := by grind
  generalize B ^ 4 = C at hC ⊢
  have h : (A - C) * (1 - 4 * X * (A + C) + 6 * X ^ 2 * (A ^ 2 + A * C + C ^ 2)
      - 4 * X ^ 3 * (A ^ 3 + A ^ 2 * C + A * C ^ 2 + C ^ 3)
      + X ^ 4 * (A ^ 4 + A ^ 3 * C + A ^ 2 * C ^ 2 + A * C ^ 3 + C ^ 4)
      - 4 * X - 6 * X ^ 2 * (A + C) - 4 * X ^ 3 * (A ^ 2 + A * C + C ^ 2)
      - X ^ 4 * (A ^ 3 + A ^ 2 * C + A * C ^ 2 + C ^ 3)) = 0 := by
    linear_combination hA - hC
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right fun h => by simpa using congrArg constantCoeff h)
