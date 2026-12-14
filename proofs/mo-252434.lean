import OMAStatements.S_mo_252434

open OMA.S_mo_252434

theorem OMA.solution : type_of% @OMA.S_mo_252434.main := by
  intro A _ _ _ _ a b h
  have hab : a * b - b * a = 1 := sub_eq_zero.mp h
  have key : ∀ n : ℕ, a * b ^ (n + 1) - b ^ (n + 1) * a = ((n : ℂ) + 1) • b ^ n := by
    intro n
    induction n with
    | zero => simp [hab]
    | succ n ih =>
      have e : a * b ^ (n + 1 + 1) - b ^ (n + 1 + 1) * a
          = (a * b ^ (n + 1) - b ^ (n + 1) * a) * b + b ^ (n + 1) * (a * b - b * a) := by
        rw [pow_succ b (n + 1)]
        simp only [mul_sub, sub_mul, mul_assoc]
        abel
      rw [e, ih, hab, smul_mul_assoc, ← pow_succ, mul_one]
      rw [show ((↑(n + 1) : ℂ) + 1) = ((n : ℂ) + 1) + 1 by push_cast; ring]
      simp only [add_smul, one_smul]
  have nz : ∀ n : ℕ, b ^ n ≠ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hb
      have := key n
      rw [hb, mul_zero, zero_mul, sub_zero, eq_comm, smul_eq_zero] at this
      rcases this with h1 | h1
      · exact Nat.cast_add_one_ne_zero n h1
      · exact ih h1
  obtain ⟨n, hn⟩ := exists_nat_gt (‖a‖ * ‖b‖ + ‖b‖ * ‖a‖)
  have hpos : 0 < ‖b ^ n‖ := norm_pos_iff.mpr (nz n)
  have hnorm : ‖((n : ℂ) + 1) • b ^ n‖ = ((n : ℝ) + 1) * ‖b ^ n‖ := by
    rw [norm_smul]
    congr 1
    exact_mod_cast Complex.norm_natCast (n + 1)
  have hle : ((n : ℝ) + 1) * ‖b ^ n‖ ≤ (‖a‖ * ‖b‖ + ‖b‖ * ‖a‖) * ‖b ^ n‖ := by
    rw [← hnorm, ← key n]
    calc ‖a * b ^ (n + 1) - b ^ (n + 1) * a‖
        ≤ ‖a * b ^ (n + 1)‖ + ‖b ^ (n + 1) * a‖ := norm_sub_le _ _
      _ ≤ ‖a‖ * (‖b ^ n‖ * ‖b‖) + (‖b ^ n‖ * ‖b‖) * ‖a‖ := by
          rw [pow_succ]
          gcongr
          · exact (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
          · exact (norm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = (‖a‖ * ‖b‖ + ‖b‖ * ‖a‖) * ‖b ^ n‖ := by ring
  have := le_of_mul_le_mul_right hle hpos
  linarith
