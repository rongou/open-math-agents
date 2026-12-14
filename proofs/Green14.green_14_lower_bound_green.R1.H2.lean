import OMAReductions.R_Green14_green_14_lower_bound_green_R1
import Mathlib

open Real
-- Step Green14.green_14_lower_bound_green.R1.H2: hypothesis H2 of reduction Green14.green_14_lower_bound_green.R1
-- Credit: @ivillar

/-!
# Comparing the two stretched exponentials

For `r ≥ 3` we have `log r ≥ 1`, so `(log r) ^ (4 / 3 - o r) ≤ (log r) ^ (2 - o r)`, and the
exponentials compare with constant `1`.
-/

open Filter Topology

theorem OMA.solution : OMA.R_Green14_green_14_lower_bound_green_R1.H2 := by
  intro c hc o
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 3] with r hr
  rw [norm_of_nonneg (exp_pos _).le, norm_of_nonneg (exp_pos _).le, one_mul]
  apply exp_le_exp.mpr
  have h3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlog : (1 : ℝ) ≤ log (r : ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]
    have := exp_one_lt_three
    linarith
  have hpow : log (r : ℝ) ^ (4 / 3 - o r) ≤ log (r : ℝ) ^ (2 - o r) :=
    rpow_le_rpow_of_exponent_le hlog (by linarith)
  exact mul_le_mul_of_nonneg_left hpow hc.le
