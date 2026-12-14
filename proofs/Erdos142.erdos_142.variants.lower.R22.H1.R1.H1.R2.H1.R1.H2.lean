import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1.H2 := by
  intro C D hC hD
  refine ⟨C + 1, D, by linarith, hD, ?_⟩
  intro m N hm hN
  have hm0 : (0:ℝ) < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : 0 < (m:ℝ) ^ D := Real.rpow_pos_of_pos hm0 D
  have hlin : C * (m:ℝ) ^ D < (C + 1) * (m:ℝ) ^ D := by
    rw [add_mul, one_mul]
    linarith
  have h1 : Real.exp (C * (m:ℝ) ^ D) < Real.exp ((C + 1) * (m:ℝ) ^ D) :=
    Real.exp_lt_exp.mpr hlin
  have hlt : Real.exp (C * (m:ℝ) ^ D) < (N:ℝ) := h1.trans_le hN
  have hN0 : (0:ℝ) < (N:ℝ) := (Real.exp_pos _).trans hlt
  have h2 : 1 < (N:ℝ) * Real.exp (-(C * (m:ℝ) ^ D)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (one_lt_div (Real.exp_pos _)).mpr hlt
  calc (N:ℝ) = (N:ℝ) * 1 := by ring
    _ < (N:ℝ) * ((N:ℝ) * Real.exp (-(C * (m:ℝ) ^ D))) := mul_lt_mul_of_pos_left h2 hN0
    _ = (N:ℝ) ^ 2 * Real.exp (-(C * (m:ℝ) ^ D)) := by ring
