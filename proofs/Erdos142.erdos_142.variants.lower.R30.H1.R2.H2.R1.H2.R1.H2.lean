import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H1_R2_H2_R1_H2_R1

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H1_R2_H2_R1_H2_R1.H2 := by
  intro c ε hc hε
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 4 / ε ≤ (n : ℝ) := ⟨⌈4 / ε⌉₊, Nat.le_ceil _⟩
  refine ⟨max 1 ((Nat.factorial n : ℝ) / c ^ n), ?_⟩
  intro t ht
  have hy : 0 ≤ c * t ^ ε := mul_nonneg hc.le (Real.rpow_nonneg ht ε)
  rcases le_total t 1 with h1 | h1
  · have he : exp (-(c * t ^ ε)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    have h4 : t ^ 4 ≤ 1 := pow_le_one₀ ht h1
    have hprod : exp (-(c * t ^ ε)) * t ^ 4 ≤ 1 := by
      calc exp (-(c * t ^ ε)) * t ^ 4 ≤ 1 * 1 :=
            mul_le_mul he h4 (pow_nonneg ht 4) zero_le_one
        _ = 1 := by ring
    exact hprod.trans (le_max_left _ _)
  · have hn4 : (4 : ℝ) ≤ ε * n := by
      rw [div_le_iff₀ hε] at hn
      linarith [mul_comm (n : ℝ) ε]
    have ht4 : t ^ 4 ≤ (t ^ ε) ^ n := by
      calc t ^ 4 = t ^ (((4 : ℕ) : ℝ)) := (Real.rpow_natCast t 4).symm
        _ ≤ t ^ (ε * n) := Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)
        _ = (t ^ ε) ^ n := Real.rpow_mul_natCast ht ε n
    have hf := Real.pow_div_factorial_le_exp _ hy n
    have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [div_le_iff₀ hfac, mul_pow] at hf
    have hcn : 0 < c ^ n := pow_pos hc n
    have key : (t ^ ε) ^ n ≤ (Nat.factorial n : ℝ) / c ^ n * exp (c * t ^ ε) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcn]
      calc (t ^ ε) ^ n * c ^ n = c ^ n * (t ^ ε) ^ n := by ring
        _ ≤ exp (c * t ^ ε) * (Nat.factorial n : ℝ) := hf
        _ = (Nat.factorial n : ℝ) * exp (c * t ^ ε) := by ring
    have hE : exp (-(c * t ^ ε)) * exp (c * t ^ ε) = 1 := by
      rw [← Real.exp_add]
      simp
    calc exp (-(c * t ^ ε)) * t ^ 4
        ≤ exp (-(c * t ^ ε)) * ((Nat.factorial n : ℝ) / c ^ n * exp (c * t ^ ε)) :=
          mul_le_mul_of_nonneg_left (ht4.trans key) (Real.exp_pos _).le
      _ = (Nat.factorial n : ℝ) / c ^ n * (exp (-(c * t ^ ε)) * exp (c * t ^ ε)) := by ring
      _ = (Nat.factorial n : ℝ) / c ^ n := by rw [hE, mul_one]
      _ ≤ max 1 ((Nat.factorial n : ℝ) / c ^ n) := le_max_right _ _
