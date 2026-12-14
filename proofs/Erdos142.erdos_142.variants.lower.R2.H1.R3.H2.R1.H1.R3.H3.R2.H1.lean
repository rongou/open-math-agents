import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H1_R3_H3_R2.H1 := by
  intro C c A hc hA
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have ht : Filter.Tendsto (fun N : ℕ => (c / 2) * Real.log (Real.log (N : ℝ)) ^ A)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (half_pos hc)
      ((_root_.tendsto_rpow_atTop hA).comp
        (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  filter_upwards [ht.eventually (Filter.eventually_ge_atTop (Real.log M))] with N hN
  change Real.log M ≤ (c / 2) * Real.log (Real.log (N : ℝ)) ^ A at hN
  set u : ℝ := Real.log (Real.log (N : ℝ)) ^ A
  have hM_le : M ≤ Real.exp ((c / 2) * u) := by
    simpa [Real.exp_log hM_pos] using Real.exp_le_exp.mpr hN
  have hC_le : C ≤ Real.exp ((c / 2) * u) := (le_max_left C 1).trans hM_le
  have hexp : C * Real.exp (-c * u) ≤ Real.exp (-(c / 2) * u) := by
    calc C * Real.exp (-c * u)
        ≤ Real.exp ((c / 2) * u) * Real.exp (-c * u) :=
          mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le
      _ = Real.exp (-(c / 2) * u) := by
          rw [← Real.exp_add]
          congr 1
          ring
  calc C * (N : ℝ) * Real.exp (-c * u)
      = (N : ℝ) * (C * Real.exp (-c * u)) := by ring
    _ ≤ (N : ℝ) * Real.exp (-(c / 2) * u) :=
        mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg N)
