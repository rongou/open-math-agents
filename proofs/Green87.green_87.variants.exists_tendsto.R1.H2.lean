import OMAReductions.R_Green87_green_87_variants_exists_tendsto_R1

import Mathlib.Analysis.PSeries

/-! The running means have absolutely summable increments. Credit: @steveDOTdigital. -/
open Filter Finset
open scoped Topology

theorem OMA.solution : OMA.R_Green87_green_87_variants_exists_tendsto_R1.H2 := by
  intro a C hC h
  let μ (n : ℕ) := (∑ j ∈ range (n + 1), a j) / ((n : ℝ) + 1)
  have err (n : ℕ) : |a (n + 1) - μ n| ≤ C / ((n : ℝ) + 1) := by
    rw [show a (n + 1) - μ n =
      (((n : ℝ) + 1) * a (n + 1) - ∑ j ∈ range (n+1), a j) / ((n : ℝ) + 1) by
        dsimp [μ]
        field_simp]
    have pos : 0 < (n : ℝ) + 1 := by positivity
    rw [abs_div, abs_of_pos pos]
    exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_add_one] using h (n+1)) pos.le
  have step (n : ℕ) :
      μ (n + 1) - μ n = (a (n+1) - μ n) / ((n : ℝ) + 2) := by
    simp only [μ, Nat.cast_add_one, sum_range_succ _ (n+1)]
    field_simp
    <;> ring
  have bd (n : ℕ) : dist (μ n) (μ (n+1)) ≤ C * (1 / ((n : ℝ) + 1)^2) := by
    have pos : 0 < (n : ℝ) + 2 := by positivity
    rw [dist_comm, Real.dist_eq, step, abs_div, abs_of_pos pos]
    refine (div_le_div_of_nonneg_right (err n) pos.le).trans ?_
    rw [div_div, mul_one_div]
    apply div_le_div_of_nonneg_left hC (by positivity)
    nlinarith
  have series : Summable (fun n : ℕ => C * (1 / ((n : ℝ) + 1)^2)) := by
    simpa only [Nat.cast_add_one] using
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).mul_left C
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ bd series)
  have e : Tendsto (fun n => a (n+1) - μ n) atTop (𝓝 0) :=
    squeeze_zero_norm (by simpa only [Real.norm_eq_abs] using err)
      (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
  exact ⟨L, (tendsto_add_atTop_iff_nat 1).mp (by simpa using e.add hL)⟩
