import OMAStatements.S_oeis_a271480

open PowerSeries OMA.S_oeis_a271480

namespace OMA.Proof_oeis_a271480

private def numerator (n : ℕ) : ℤ :=
  93 + 3 * (-1) ^ n + 88 * (n : ℤ) + 4 * (n : ℤ) ^ 2 + 8 * (n : ℤ) ^ 3 + 2 * (n : ℤ) ^ 4

/-- The fifth difference kills the quartic, and the sum of successive terms kills the alternating term. -/
private lemma numerator_rec (n : ℕ) (hn : 5 < n) :
    numerator n = 4 * numerator (n - 1) - 5 * numerator (n - 2) +
      5 * numerator (n - 4) - 4 * numerator (n - 5) + numerator (n - 6) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 6 := ⟨n - 6, by omega⟩
  rw [show k + 6 - 1 = k + 5 by omega, show k + 6 - 2 = k + 4 by omega,
    show k + 6 - 4 = k + 2 by omega, show k + 6 - 5 = k + 1 by omega,
    Nat.add_sub_cancel]
  simp only [numerator, Nat.cast_add, Nat.cast_ofNat, pow_add]
  ring

private lemma numerator_dvd (n : ℕ) : (96 : ℤ) ∣ numerator n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 5 < n
    · rw [numerator_rec n hn]
      exact dvd_add (dvd_sub (dvd_add (dvd_sub
        (dvd_mul_of_dvd_right (ih (n - 1) (by omega)) 4)
        (dvd_mul_of_dvd_right (ih (n - 2) (by omega)) 5))
        (dvd_mul_of_dvd_right (ih (n - 4) (by omega)) 5))
        (dvd_mul_of_dvd_right (ih (n - 5) (by omega)) 4))
        (ih (n - 6) (by omega))
    · interval_cases n <;> decide

private lemma a_scaled (n : ℕ) : a n * 96 = numerator n :=
  Int.ediv_mul_cancel (numerator_dvd n)

private lemma recurrence (n : ℕ) (hn : 5 < n) :
    a n = 4 * a (n - 1) - 5 * a (n - 2) + 5 * a (n - 4) - 4 * a (n - 5) + a (n - 6) := by
  have h := numerator_rec n hn
  simp only [← a_scaled] at h
  omega

/-- The coefficients in degrees at least six vanish by the recurrence.
adapted from `a_gf` in proofs/oeis-a005908.lean. -/
private lemma generating_function :
    mk a * ((1 - X) ^ 5 * (1 + X)) =
      (1 - 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 : PowerSeries ℤ) := by
  have lhs : mk a * ((1 - X) ^ 5 * (1 + X)) =
      mk a - C 4 * (mk a * X ^ 1) + C 5 * (mk a * X ^ 2) -
        C 5 * (mk a * X ^ 4) + C 4 * (mk a * X ^ 5) - mk a * X ^ 6 := by
    rw [map_ofNat C 4, map_ofNat C 5]
    ring
  have rhs : (1 - 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 : PowerSeries ℤ) =
      1 - C 2 * X ^ 1 + X ^ 2 + C 2 * X ^ 3 - X ^ 4 := by
    rw [map_ofNat C 2, pow_one]
  rw [lhs, rhs]
  ext n
  simp only [map_add, map_sub, coeff_C_mul_X_pow]
  simp only [coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow]
  by_cases hn : 5 < n
  · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega),
      if_pos (show 6 ≤ n by omega), if_neg (show n ≠ 0 by omega),
      if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega),
      if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega)]
    linarith only [recurrence n hn]
  · interval_cases n <;> decide

end OMA.Proof_oeis_a271480

open OMA.Proof_oeis_a271480 in
theorem OMA.solution : type_of% @OMA.S_oeis_a271480.main :=
  ⟨recurrence, generating_function⟩
