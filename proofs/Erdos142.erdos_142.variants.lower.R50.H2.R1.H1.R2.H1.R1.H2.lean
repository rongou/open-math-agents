import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R2_H1_R1

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R1_H1_R2_H1_R1.H2 := by
  intro B
  refine ⟨B + 1, ?_⟩
  intro N q hq hN
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have hX : (2 : ℝ) ≤ 2 + Real.log (q : ℝ) := by linarith
  have hXB : 0 < (2 + Real.log (q : ℝ)) ^ B := pow_pos (by linarith) B
  have hlt : (2 + Real.log (q : ℝ)) ^ B < (2 + Real.log (q : ℝ)) ^ (B + 1) := by
    rw [pow_succ]
    have hm := mul_le_mul_of_nonneg_left hX hXB.le
    linarith
  have h1 : Real.exp ((2 + Real.log (q : ℝ)) ^ B) < (N : ℝ) :=
    (Real.exp_lt_exp.mpr hlt).trans_le hN
  have hN0 : (0 : ℝ) < (N : ℝ) := (Real.exp_pos _).trans h1
  rw [lt_div_iff₀ (Real.exp_pos _)]
  have h2 := mul_lt_mul_of_pos_left h1 hN0
  calc (N : ℝ) * Real.exp ((2 + Real.log (q : ℝ)) ^ B) < (N : ℝ) * (N : ℝ) := h2
    _ = (N : ℝ) ^ 2 := by ring
