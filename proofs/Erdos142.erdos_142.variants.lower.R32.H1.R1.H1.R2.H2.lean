import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2

/-! A multiple of the binary logarithm absorbs the cubic loss. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2.H2 := by
  intro C J
  have growth := tendsto_pow_const_div_const_pow_of_one_lt (2 * C)
    (by norm_num : (1 : ℝ) < 2)
  have eventual : ∀ᶠ n : ℕ in Filter.atTop, n ^ (2 * C) ≤ 2 ^ n := by
    filter_upwards [growth.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    change (n : ℝ) ^ (2 * C) / 2 ^ n < 1 at hn
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp hn
    rw [one_mul] at h
    exact_mod_cast h.le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 eventual
  filter_upwards [Filter.eventually_ge_atTop (2 ^ (N + J + 4) : ℕ)] with m hm
  let n := Nat.log 2 m
  have hn : N + J + 4 ≤ n := Nat.le_log_of_pow_le (by decide) hm
  refine ⟨(n + 1) * 3, by omega, ?_, ?_⟩
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le 3
  · have hj : (n + 1) * 3 ≤ n ^ 2 := by
      have hn4 : 4 ≤ n := by omega
      nlinarith [Nat.mul_le_mul_right n hn4]
    calc
      _ ≤ (n ^ 2) ^ C := Nat.pow_le_pow_left hj C
      _ = n ^ (2 * C) := (pow_mul n 2 C).symm
      _ ≤ 2 ^ n := hN n (by omega)
      _ ≤ m := Nat.pow_log_le_self 2 (by
        have hp : 0 < (2 : ℕ) ^ (N + J + 4) := by positivity
        omega)
