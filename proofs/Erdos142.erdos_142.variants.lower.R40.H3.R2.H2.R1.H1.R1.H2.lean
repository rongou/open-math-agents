import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R2_H2_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R40.H3.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R40.H3.R2.H2.R1.H1.R1
-- Credit: @MatEE404
-- H2 := for each C, every large j has m >= 2 with m^C <= j and j^3 <= 2^m.
-- Proof: m = 3 (log2 j + 1); then j^3 < 2^m, and (3k+3)^C <= 2^k for large k = log2 j
-- (polynomial = o(2^k)), while 2^k <= j.

open Filter

lemma poly_le_two_pow (C : ℕ) : ∀ᶠ k : ℕ in atTop, (3 * k + 3) ^ C ≤ 2 ^ k := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) C (by norm_num : (1 : ℝ) < 2)).bound
    (show (0 : ℝ) < 1 / 6 ^ C by positivity)
  filter_upwards [h, eventually_ge_atTop 1] with k hk hk1
  rw [norm_pow, norm_pow, Real.norm_natCast, Real.norm_two] at hk
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have : ((3 * k + 3 : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ k := by
    calc ((3 * k + 3 : ℕ) : ℝ) ^ C ≤ (6 * (k : ℝ)) ^ C := by
          apply pow_le_pow_left₀ (by positivity); push_cast; linarith
      _ = 6 ^ C * (k : ℝ) ^ C := by rw [mul_pow]
      _ ≤ 6 ^ C * (1 / 6 ^ C * 2 ^ k) := by gcongr
      _ = 2 ^ k := by field_simp
  exact_mod_cast this

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R2_H2_R1_H1_R1.H2 := by
  intro C
  obtain ⟨K, hK⟩ := eventually_atTop.mp (poly_le_two_pow C)
  refine eventually_atTop.mpr ⟨2 ^ K, fun j hj => ?_⟩
  have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have hj0 : j ≠ 0 := by omega
  have hk : K ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by norm_num) hj
  refine ⟨3 * Nat.log 2 j + 3, by omega, ?_, ?_⟩
  · exact (hK _ hk).trans (Nat.pow_log_le_self 2 hj0)
  · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) j
    calc j ^ 3 ≤ (2 ^ (Nat.log 2 j).succ) ^ 3 := Nat.pow_le_pow_left hlt.le 3
      _ = 2 ^ (3 * Nat.log 2 j + 3) := by rw [← pow_mul]; congr 1; omega
