import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2

/-! A dyadic scale for cubic growth. -/

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2.H2 := by
  intro C M
  have eventual : ∀ᶠ n : ℕ in atTop, n ^ (C + 1) ≤ 2 ^ n := by
    filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt (C + 1)
      (by norm_num : (1 : ℝ) < 2)).eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with n hn
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp hn
    simp only [one_mul] at h
    exact_mod_cast h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventual
  let K := max (max N M) (max (4 ^ C) 3)
  filter_upwards [eventually_ge_atTop (2 ^ K)] with j hj
  let n := Nat.log 2 j
  have hn : K ≤ n := Nat.le_log_of_pow_le (by decide) hj
  dsimp [K] at hn
  have h3 : 3 ≤ n := by omega
  refine ⟨4 * n, by omega, ?_, ?_⟩
  · have hu : j < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by decide) j
    have hc : j ^ 3 < (2 ^ (n + 1)) ^ 3 := by gcongr
    rw [← pow_mul] at hc
    exact hc.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  · calc
      (4 * n) ^ C = 4 ^ C * n ^ C := mul_pow _ _ _
      _ ≤ n * n ^ C := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ (C + 1) := by rw [pow_succ, mul_comm]
      _ ≤ 2 ^ n := hN n (by omega)
      _ ≤ j := Nat.pow_log_le_self 2 (by
        have hp : 0 < 2 ^ K := by positivity
        exact (hp.trans_le hj).ne')
