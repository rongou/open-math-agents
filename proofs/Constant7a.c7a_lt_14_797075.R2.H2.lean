import OMAReductions.R_Constant7a_c7a_lt_14_797075_R2

open Filter Real

theorem OMA.solution : OMA.R_Constant7a_c7a_lt_14_797075_R2.H2 := by
  intro p hp h
  obtain ⟨C, hC0, hC⟩ := h.exists_pos
  have : LiouvilleWith (p / 2) (π ^ 2) := by
    refine ⟨C * (2 * π + C), Tendsto.frequently_map _ (tendsto_pow_atTop two_ne_zero) (fun n ⟨hn, m, hne, hlt⟩ => ⟨m ^ 2, fun e => ?_, ?_⟩) hC⟩
    · push_cast at e
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (e.trans (div_pow _ _ _).symm) with h1 | h1
      exacts [hne h1, irrational_pi ⟨-m / n, by push_cast; rw [h1]; ring⟩]
    have hnp : (1 : ℝ) ≤ (n : ℝ) ^ p := one_le_rpow (by exact_mod_cast hn) hp
    push_cast
    rw [← rpow_natCast_mul (by positivity), show ((2:ℕ):ℝ) * (p/2) = p by push_cast; ring]
    have := div_le_self hC0.le hnp
    rw [abs_lt, ← div_pow, mul_comm C, mul_div_assoc] at *
    generalize C / _ = e at *
    generalize (m:ℝ) / n = x at *
    have := pi_pos
    constructor <;> nlinarith [mul_pos (sub_pos.2 hlt.1) (sub_pos.2 hlt.2)]
  simpa [div_eq_mul_inv] using this.mul_rat (r := 6⁻¹) (by norm_num)
