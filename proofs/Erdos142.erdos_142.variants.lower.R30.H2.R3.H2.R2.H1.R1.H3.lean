import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R30.H2.R3.H2.R2.H1.R1.H3: hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R30.H2.R3.H2.R2.H1.R1
-- Credit: @MatEE404
-- H3 := for fixed c, d and large N: 2 <= exp(X^16) and (2 exp(X^16)^c)^d < exp(L_M^17) for M >= N,
-- where X = log log N, L_M = log log M.
-- Proof: take X >= d + c d + 1; then d (log 2 + c X^16) <= (d + c d) X^16 < X^17 <= L_M^17,
-- since log log is monotone and log 2 < 1 <= X^16.

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R1.H3 := by
  intro c d
  have hll : Tendsto (fun N : ℕ => log (log (N : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hll.eventually_ge_atTop ((d : ℝ) + c * d + 1), eventually_ge_atTop 3]
    with N hX hN3
  set X := log (log (N : ℝ)) with hXdef
  have hcd : (0 : ℝ) ≤ d + c * d := by positivity
  have hX1 : 1 ≤ X := by linarith
  have hX16 : 1 ≤ X ^ 16 := one_le_pow₀ hX1
  have he : (2 : ℝ) ≤ exp (X ^ 16) := by
    have := add_one_le_exp (X ^ 16)
    linarith
  refine ⟨he, fun M hM => ?_⟩
  have hN : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hMN : (N : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hlogN : 0 < log (N : ℝ) := log_pos (by linarith)
  have hXM : X ≤ log (log (M : ℝ)) := log_le_log hlogN (log_le_log (by linarith) hMN)
  have hl2 : log 2 < 1 := by
    have := log_two_lt_d9
    norm_num at this
    linarith
  have hrw : (2 * exp (X ^ 16) ^ c) ^ d = exp (d * (log 2 + c * X ^ 16)) := by
    rw [exp_nat_mul, exp_add, exp_log (by norm_num), exp_nat_mul]
  have hden : (2 * exp (X ^ 16) ^ c) ^ d < exp ((log (log (M : ℝ))) ^ 17) := by
    rw [hrw, exp_lt_exp]
    calc (d : ℝ) * (log 2 + c * X ^ 16) ≤ d * (X ^ 16 + c * X ^ 16) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (d + c * d) * X ^ 16 := by ring
      _ < (d + c * d + 1) * X ^ 16 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ ≤ X * X ^ 16 := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = X ^ 17 := by ring
      _ ≤ (log (log (M : ℝ))) ^ 17 := pow_le_pow_left₀ (by linarith) hXM 17
  exact div_lt_div_of_pos_left hM0 (by positivity) hden
