import OMAStatements.S_oeis_a087214

/-! Multiplying the generating function by its denominator gives a
two-step identity. Subtracting consecutive instances yields the recurrence. -/
open PowerSeries OMA.S_oeis_a087214 in
theorem OMA.solution : type_of% @OMA.S_oeis_a087214.main := by
  have egf : (1 - (1 / 2 : ℚ) • PowerSeries.X ^ 2) * E = PowerSeries.exp ℚ := by
    unfold E
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
  have step (m : ℕ) : 2 * a (m + 2) - ((m : ℚ) + 2) * (m + 1) * a m = 2 := by
    have h := congrArg (coeff (m + 2)) egf
    rw [sub_mul, one_mul, map_sub, smul_mul_assoc, LinearMap.map_smul, coeff_X_pow_mul',
      if_pos (by omega), coeff_exp] at h
    simp at h
    have hp : (0 : ℚ) < m.factorial := by exact_mod_cast m.factorial_pos
    unfold a
    rw [Nat.factorial_succ, Nat.factorial_succ] at h ⊢
    push_cast at h ⊢
    field_simp at h
    linarith
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.reduceSubDiff]
  have h := step (m + 1)
  push_cast at h ⊢
  linear_combination h - step m
