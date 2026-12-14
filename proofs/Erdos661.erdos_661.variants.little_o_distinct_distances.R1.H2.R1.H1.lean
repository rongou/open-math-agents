import OMAReductions.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1
import Mathlib

-- Step Erdos661.erdos_661.variants.little_o_distinct_distances.R1.H2.R1.H1: hypothesis H1 of reduction Erdos661.erdos_661.variants.little_o_distinct_distances.R1.H2.R1

/-!
Bridge. Since `2 ^ (Nat.log 2 n) ≤ n`, `Nat.log 2 n ≤ log n / log 2`. For `n ≥ max N₀ 3` the
bound `n ^ 2 ≤ C (Nat.log 2 n) D ^ 2` gives `(log 2 / C) n ^ 2 / log n ≤ D ^ 2`, that is
`c n / sqrt (log n) ≤ D` with `c = sqrt (log 2 / C)`.
-/

open Filter Asymptotics in
theorem OMA.solution :
    OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos661_erdos_661_variants_little_o_distinct_distances_R1_H2_R1.H1
  rintro ⟨C, N₀, hC, h⟩
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.sqrt (Real.log 2 / C), Real.sqrt_pos.mpr (by positivity), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 3, fun n hn => ?_⟩
  have h1 := h n (le_of_max_le_left hn)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (le_of_max_le_right hn)
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  set D : ℝ := (minimalDistinctDistances (EuclideanSpace ℝ (Fin 2)) (2 * n) : ℝ) with hD
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  set L : ℕ := Nat.log 2 n with hL
  have hLle : (L : ℝ) * Real.log 2 ≤ Real.log n := by
    have hp : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hp' : ((2 : ℝ)) ^ L ≤ (n : ℝ) := by exact_mod_cast hp
    have := Real.log_le_log (by positivity) hp'
    rwa [Real.log_pow] at this
  have h1' : (n : ℝ) ^ 2 ≤ (C : ℝ) * (L : ℝ) * D ^ 2 := by
    rw [hD]; exact_mod_cast h1
  have hsq : (Real.log 2 / C) * (n : ℝ) ^ 2 / Real.log n ≤ D ^ 2 := by
    rw [div_le_iff₀ hlog, div_mul_eq_mul_div, div_le_iff₀ hCpos]
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hLle (by positivity : (0 : ℝ) ≤ (C : ℝ) * D ^ 2)]
  have hlhs0 : 0 ≤ Real.sqrt (Real.log 2 / C) * ((n : ℝ) / Real.sqrt (Real.log n)) := by positivity
  rw [← pow_le_pow_iff_left₀ hlhs0 hD0 (by norm_num : (2 : ℕ) ≠ 0)]
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlog.le]
  calc Real.log 2 / C * ((n : ℝ) ^ 2 / Real.log n) = (Real.log 2 / C) * (n : ℝ) ^ 2 / Real.log n := by ring
    _ ≤ D ^ 2 := hsq
