import OMAReductions.R_oeis_a287251_R1
-- Step oeis-a287251.R1.H1: hypothesis H1 of reduction oeis-a287251.R1
-- Credit: @muhuuh

/-- `Nat.log 3 n ≤ Real.log n`: from `3 ^ (log₃ n) ≤ n` and `1 < Real.log 3`. -/
lemma natLog3_le_log (n : ℕ) : ((Nat.log 3 n : ℕ) : ℝ) ≤ Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have hp : (3 : ℝ) ^ (Nat.log 3 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 3 hpos.ne'
    have hl := Real.log_le_log (by positivity) hp
    rw [Real.log_pow] at hl
    nlinarith [Real.lt_log_iff_exp_lt (x := (1 : ℝ)) (y := (3 : ℝ)) (by norm_num) |>.mpr
      (by linarith [Real.exp_one_lt_d9]), Nat.cast_nonneg (α := ℝ) (Nat.log 3 n)]

theorem OMA.solution : OMA.R_oeis_a287251_R1.H1 := by
  rintro ⟨k, hk, C, N, h⟩
  refine ⟨(k : ℝ), by exact_mod_cast hk, (C : ℝ), N, fun n hn he => ?_⟩
  have h1 := h n hn he
  rw [Real.rpow_natCast]
  have h2 : ((Nat.log 3 n : ℕ) : ℝ) ^ k ≤ (Real.log n) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (natLog3_le_log n) k
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  calc _ ≤ ((C * Nat.log 3 n ^ k : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (C : ℝ) * ((Nat.log 3 n : ℕ) : ℝ) ^ k := by push_cast; ring
    _ ≤ (C : ℝ) * (Real.log n) ^ k := mul_le_mul_of_nonneg_left h2 hC

