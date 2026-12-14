import OMAStatements.S_oeis_a301710

open PowerSeries OMA.S_oeis_a301710

theorem OMA.solution : type_of% @OMA.S_oeis_a301710.main := by
  obtain ⟨A, hA, hAQ⟩ : ∃ A : PowerSeries ℚ, (∀ n, a n = coeff n A) ∧
      A * (X ^ 4 - X ^ 3 * C 2 + X ^ 2 * C 2 - X ^ 1 * C 2 + 1) =
        X ^ 4 + C 3 * X ^ 3 + C 3 * X ^ 2 + C 3 * X ^ 1 + 1 := by
    refine ⟨_, fun n => rfl, ?_⟩
    rw [show (X ^ 4 - X ^ 3 * C 2 + X ^ 2 * C 2 - X ^ 1 * C 2 + 1 : PowerSeries ℚ) =
      (X ^ 2 + 1) * (X - 1) ^ 2 by simp [map_ofNat]; ring, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp),
      mul_one]
    simp [map_ofNat]
  have r k := congrArg (coeff k) hAQ
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', map_add, map_sub,
    coeff_X_pow, coeff_one, ← hA] at r
  have r0 := r 0; have r1 := r 1; have r2 := r 2; have r3 := r 3
  simp at r0 r1 r2 r3
  have c n (hn : 1 ≤ n) : 4 * a n = 22 * n + if n % 4 = 1 then -2 else if n % 4 = 3 then 2 else 0 := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases h : n ≤ 3
      · interval_cases n <;> norm_num <;> linarith
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        have := r (m + 4)
        have := ih m; have := ih (m + 1); have := ih (m + 2); have := ih (m + 3)
        rcases m with _ | m
        · norm_num at *; linarith
        · simp [show m + 1 + 4 - 4 = m + 1 by omega] at *
          rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;>
            simp [Nat.add_mod, h] at * <;> linarith
  intro n hn
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ n = 4 * k + r := ⟨n / 4, n % 4, by omega, by omega⟩
  have := c _ hn
  rw [show 1 + (4 * k + r) = 1 + r + 4 * k by ring]
  simp only [pow_add, pow_mul, Complex.I_pow_four, Even.neg_pow (by decide : Even 4), one_pow, mul_one]
  rw [show (a (4 * k + r) : ℂ) = ((4 * a (4 * k + r) : ℚ) : ℂ) / 4 by push_cast; ring, this]
  interval_cases r <;> simp [pow_succ] <;> ring_nf
