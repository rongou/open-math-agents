import OMAStatements.S_oeis_a134016

open OMA.S_oeis_a134016 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a134016.main := by
  have hrec (k : ℕ) : a (k + 5) = 4 * a (k + 3) + a (k + 1) := by
    simp [a, Fin.sum_univ_four, v, Matrix.mulVec, dotProduct, M, p]; ring
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa only [Nat.reduceSubDiff] using hrec k
  · let A : ℚ⟦X⟧ := mk fun n => (a n : ℚ)
    change A * (X ^ 4 + 4 * X ^ 2 - 1) = _
    rw [show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm,
      show (6 : ℚ⟦X⟧) = C 6 from (map_ofNat C 6).symm,
      show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm]
    rw [show (X * (X ^ 3 - C 2 * X ^ 2 - C 6 * X - C 2) : ℚ⟦X⟧) =
      X ^ 4 - X ^ 3 * C 2 - X ^ 2 * C 6 - X ^ 1 * C 2 by ring]
    ext n
    simp only [mul_add, mul_sub, mul_one, show A * (C 4 * X ^ 2) = A * X ^ 2 * C 4 by ring,
      map_add, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_X_pow, A]
    by_cases h : n < 5
    · interval_cases n <;> decide +kernel
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
      simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, Nat.reduceSub, zero_mul, sub_zero]
      rw [hrec]
      push_cast
      ring
