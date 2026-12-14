import OMAStatements.S_oeis_a299272


open PowerSeries OMA.S_oeis_a299272

theorem OMA.solution : type_of% @OMA.S_oeis_a299272.main := by
  have hD : constantCoeff ((1 - X ^ 3) ^ 3 : ℚ⟦X⟧) ≠ 0 := by simp
  have hmk : PowerSeries.mk a = ((X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3 : ℚ⟦X⟧) *
      ((1 - X ^ 3) ^ 3)⁻¹ := by
    ext n
    simp [a]
  have h1 : PowerSeries.mk a * ((1 - X ^ 3) ^ 3 : ℚ⟦X⟧) =
      (X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3 := by
    rw [hmk, mul_assoc, PowerSeries.inv_mul_cancel _ hD, mul_one]
  refine ⟨?_, ?_⟩
  · have e : ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 3 : ℚ⟦X⟧) = (1 - X ^ 3) ^ 3 := by ring
    rw [e, h1]
    ring
  · intro n hn
    have e3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
    have e6 : (6 : ℚ⟦X⟧) = C (6 : ℚ) := (map_ofNat C 6).symm
    have e18 : (18 : ℚ⟦X⟧) = C (18 : ℚ) := (map_ofNat C 18).symm
    have e34 : (34 : ℚ⟦X⟧) = C (34 : ℚ) := (map_ofNat C 34).symm
    have e45 : (45 : ℚ⟦X⟧) = C (45 : ℚ) := (map_ofNat C 45).symm
    have eL : PowerSeries.mk a * ((1 - X ^ 3) ^ 3 : ℚ⟦X⟧) =
        PowerSeries.mk a - C (3 : ℚ) * (PowerSeries.mk a * X ^ 3)
          + C (3 : ℚ) * (PowerSeries.mk a * X ^ 6) - PowerSeries.mk a * X ^ 9 := by
      rw [← e3]
      ring
    have eN : ((X ^ 2 + 1) * (X ^ 4 + 3 * X ^ 3 + 5 * X ^ 2 + 3 * X + 1) * (X + 1) ^ 3 : ℚ⟦X⟧) =
        1 + C (6 : ℚ) * X ^ 1 + C (18 : ℚ) * X ^ 2 + C (34 : ℚ) * X ^ 3 + C (45 : ℚ) * X ^ 4 + C (45 : ℚ) * X ^ 5 + C (34 : ℚ) * X ^ 6 + C (18 : ℚ) * X ^ 7 + C (6 : ℚ) * X ^ 8 + X ^ 9 := by
      rw [← e6, ← e18, ← e34, ← e45]
      ring
    have h2 := congrArg (coeff n) h1
    rw [eL, eN] at h2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    simp (disch := omega) only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_mul_X_pow', coeff_one,
      coeff_X_pow, coeff_C, if_pos, if_neg] at h2
    linear_combination h2

