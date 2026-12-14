import OMAReductions.R_Erdos89_erdos_89_R3
import Mathlib

open Filter EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3.H1 := by
  rintro ⟨C, N₀, hb⟩
  refine Asymptotics.IsBigO.of_bound (2 * (C : ℝ)) ?_
  rw [eventually_atTop]
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hN0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set g : ℝ := (minimalDistinctDistances ℝ² n : ℝ) with hg
  have hg0 : 0 ≤ g := Nat.cast_nonneg _
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  set L : ℕ := Nat.log 2 n with hL
  have hpowL : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hLlog : (L : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpowL)
  have hL2 : (L : ℝ) ≤ 2 * Real.log n := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    nlinarith [Real.log_two_gt_d9]
  have hb' : ((n : ℝ)) ^ 2 ≤ (C : ℝ) ^ 2 * g ^ 2 * L := by
    have := hb n hN0
    rw [hg]; exact_mod_cast this
  have hsq : (n : ℝ) ^ 2 ≤ (2 * (C : ℝ) * g * Real.sqrt (Real.log n)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlog.le]
    have hCg : 0 ≤ (C : ℝ) ^ 2 * g ^ 2 := by positivity
    nlinarith
  have hs0 : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlog
  have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hs0.le), Real.norm_of_nonneg hg0]
  rw [div_le_iff₀ hs0]
  linarith
