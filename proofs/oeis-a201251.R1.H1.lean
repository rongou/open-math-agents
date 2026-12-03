import OMAReductions.R_oeis_a201251_R1

theorem OMA.solution : OMA.R_oeis_a201251_R1.H1 := by
  intro h p q hp hq hpq hgap
  have h50 := h p q hp hq hpq hgap
  have hq0 : q ≠ 0 := by omega
  have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq0
  have hpow : (3:ℝ) ^ (Nat.log 3 q) ≤ (q:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 3 hq0
  have hlog3 : (1:ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hL : (Nat.log 3 q : ℝ) * Real.log 3 ≤ Real.log q := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hn0 : (0:ℝ) ≤ (Nat.log 3 q : ℝ) := Nat.cast_nonneg _
  have hL1 : (Nat.log 3 q : ℝ) ≤ (Nat.log 3 q : ℝ) * Real.log 3 :=
    le_mul_of_one_le_right hn0 hlog3.le
  have hL2 : (Nat.log 3 q : ℝ) ≤ Real.log q := le_trans hL1 hL
  have h8 : (Nat.log 3 q : ℝ) ^ 8 ≤ Real.log q ^ 8 := pow_le_pow_left₀ hn0 hL2 8
  generalize hd : q - p = d at h50 ⊢
  have h50R : (50:ℝ) * (d:ℝ) < (Nat.log 3 q : ℝ) ^ 8 := by exact_mod_cast h50
  have hc : (0.02:ℝ) = 1 / 50 := by norm_num
  rw [hc]
  linarith
