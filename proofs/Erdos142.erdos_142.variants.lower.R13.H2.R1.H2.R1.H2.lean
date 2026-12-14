import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R13.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R13.H2.R1.H2.R1
-- Credit: @dogaozden

open EuclideanGeometry
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R1.H2
  intro C M
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1:ℝ) < 2)
  have hK : (0:ℝ) < ((M + 6 : ℕ) : ℝ) ^ C := by positivity
  have h2 := h1.eventually (gt_mem_nhds (show (0:ℝ) < 1 / ((M + 6 : ℕ) : ℝ) ^ C by positivity))
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp h2
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (L0 + 1), fun j hj => ?_⟩
  have hL : L0 + 1 ≤ Nat.log 2 j := by
    first
      | exact Nat.le_log_of_pow_le (by norm_num) hj
      | exact (Nat.pow_le_iff_le_log (by norm_num) (by have := Nat.one_le_two_pow (n := L0 + 1); omega)).mp hj
  have hj0 : j ≠ 0 := by
    have := Nat.one_le_two_pow (n := L0 + 1)
    omega
  have hpow : 2 ^ Nat.log 2 j ≤ j := Nat.pow_log_le_self 2 hj0
  have hlt : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
  refine ⟨M + 3 * Nat.log 2 j + 3, by omega, ?_, ?_⟩
  · have h3 : j ^ 3 < (2 ^ (Nat.log 2 j + 1)) ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
    have h4 : (2 ^ (Nat.log 2 j + 1)) ^ 3 = 2 ^ (3 * Nat.log 2 j + 3) := by
      rw [← pow_mul]
      ring_nf
    have h5 : 2 ^ (3 * Nat.log 2 j + 3) ≤ 2 ^ (M + 3 * Nat.log 2 j + 3) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have hLpos : 1 ≤ Nat.log 2 j := by omega
    have hb : M + 3 * Nat.log 2 j + 3 ≤ (M + 6) * Nat.log 2 j := by nlinarith
    have h6 := hL0 (Nat.log 2 j) (by omega)
    have h6' : ((Nat.log 2 j : ℕ) : ℝ) ^ C < 1 / ((M + 6 : ℕ) : ℝ) ^ C * (2:ℝ) ^ (Nat.log 2 j) :=
      (div_lt_iff₀ (by positivity)).mp h6
    have h7a := mul_lt_mul_of_pos_left h6' hK
    have e : ((M + 6 : ℕ) : ℝ) ^ C * (1 / ((M + 6 : ℕ) : ℝ) ^ C * (2:ℝ) ^ (Nat.log 2 j)) =
        (2:ℝ) ^ (Nat.log 2 j) := by field_simp
    have h8 : ((M + 3 * Nat.log 2 j + 3 : ℕ) : ℝ) ^ C ≤
        ((M + 6 : ℕ) : ℝ) ^ C * ((Nat.log 2 j : ℕ) : ℝ) ^ C := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast hb
    have h9r : ((M + 3 * Nat.log 2 j + 3 : ℕ) : ℝ) ^ C < (2:ℝ) ^ (Nat.log 2 j) := by linarith
    have h9 : (M + 3 * Nat.log 2 j + 3) ^ C < 2 ^ (Nat.log 2 j) := by exact_mod_cast h9r
    omega
