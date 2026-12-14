import OMAStatements.S_oeis_a190160

-- Problem: A190160: Number of peakless Motzkin paths of length n containing no subwords of  type uh^ju or dh^jd (j>=1), where u=(1,1), h=(1,0), and d=(1,-1) (can be easily expressed using RNA secondary structure terminology).
-- Upstream: formal-conjectures statements/oeis-a190160.lean:0 (declaration OMA.S_oeis_a190160.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open PowerSeries

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a190160.main := by
  intro G hG n hn
  have d := congrArg (derivative ℚ) hG
  simp only [sq, map_add, map_sub, Derivation.leibniz, derivative_X, Derivation.map_one_eq_zero, smul_eq_mul] at d
  have k : C 1 * (X * derivative ℚ G) + C (-5) * (X * (X * derivative ℚ G)) + C 8 * (X ^ 2 * (X * derivative ℚ G))
      + C (-2) * (X ^ 3 * (X * derivative ℚ G)) + C (-8) * (X ^ 4 * (X * derivative ℚ G))
      + C 6 * (X ^ 5 * (X * derivative ℚ G)) + C 9 * (X ^ 6 * (X * derivative ℚ G))
      + C (-15) * (X ^ 7 * (X * derivative ℚ G)) + C 7 * (X ^ 8 * (X * derivative ℚ G))
      + C (-1) * (X ^ 9 * (X * derivative ℚ G)) + C 2 * G + C (-11) * (X * G) + C 22 * (X ^ 2 * G)
      + C (-15) * (X ^ 3 * G) + C (-7) * (X ^ 4 * G) + C 18 * (X ^ 5 * G) + C (-9) * (X ^ 6 * G)
      + C (-9) * (X ^ 7 * G) + C 7 * (X ^ 8 * G) + C (-1) * (X ^ 9 * G) = C 2 + C (-8) * X
      + C 10 * X ^ 2 + C 4 * X ^ 3 + C (-14) * X ^ 4 + C 8 * X ^ 5 + C (-2) * X ^ 6 := by
    refine mul_left_cancel₀ (a := (-1 + 2 * X - 2 * X ^ 2 + 3 * X ^ 3 - X ^ 4 : ℚ⟦X⟧) + (2 * X ^ 2 - 6 * X ^ 3 + 6 * X ^ 4 - 2 * X ^ 5) * G) (fun h => by simpa using congrArg constantCoeff h) ?_
    simp only [map_ofNat, map_neg, map_one]
    linear_combination (-2 + 9 * X - 16 * X ^ 2 + 14 * X ^ 3 - 8 * X ^ 4 - 6 * X ^ 5 + 36 * X ^ 6 - 39 * X ^ 7 + 18 * X ^ 8 - 3 * X ^ 9) * hG
      - (X - 5 * X ^ 2 + 8 * X ^ 3 - 2 * X ^ 4 - 8 * X ^ 5 + 6 * X ^ 6 + 9 * X ^ 7 - 15 * X ^ 8 + 7 * X ^ 9 - X ^ 10) * d
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  have e := congrArg (coeff (m + 9)) k
  have hH (k : ℕ) : coeff k (X * derivative ℚ G) = k * coeff k G := by
    cases k <;> simp [coeff_derivative, mul_comm]
  simp [coeff_X_pow_mul', coeff_X_pow, hH] at e
  simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat]
  linear_combination e
