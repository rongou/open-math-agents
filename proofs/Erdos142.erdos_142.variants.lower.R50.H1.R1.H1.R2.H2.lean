import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2

/-! A squared binary logarithm bounds the required palette scale. -/

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2.H2 := by
  intro C p t
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (2 * C) (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  let B := N + 2 * p + t + 1
  filter_upwards [eventually_ge_atTop (2 ^ B : ℕ)] with m hm
  have hmpos : m ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (show 0 < 2 ^ B by positivity) hm)
  let n := Nat.log 2 m
  have hn : B ≤ n := (Nat.le_log_iff_pow_le (by decide) hmpos).2 hm
  have hlarge : N ≤ n := by dsimp [B] at hn; omega
  have hp : 2 * p ≤ n := by dsimp [B] at hn; omega
  have hpos : 1 ≤ n := by dsimp [B] at hn; omega
  have ht : t ≤ n := by dsimp [B] at hn; omega
  have hnle : n ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul_left n hpos]
  refine ⟨n ^ 2, ht.trans hnle, ?_, ?_⟩
  · have he : (n + 1) * p ≤ n ^ 2 := by
      nlinarith [Nat.mul_le_mul_right p hpos, Nat.mul_le_mul_left n hp]
    calc
      (m + 1) ^ p ≤ (2 ^ (n + 1)) ^ p :=
        Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) m) _
      _ = 2 ^ ((n + 1) * p) := (pow_mul ..).symm
      _ ≤ 2 ^ (n ^ 2) := Nat.pow_le_pow_right (by decide) he
  · have hr : (n : ℝ) ^ (2 * C) / 2 ^ n < 1 := hN n hlarge
    have hr' : (n : ℝ) ^ (2 * C) < 2 ^ n := by
      simpa using (div_lt_iff₀ (show (0 : ℝ) < 2 ^ n by positivity)).mp hr
    have hnat : n ^ (2 * C) < 2 ^ n := by exact_mod_cast hr'
    rw [← pow_mul]
    exact hnat.le.trans (Nat.pow_log_le_self 2 hmpos)
