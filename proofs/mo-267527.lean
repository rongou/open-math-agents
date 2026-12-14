import OMAStatements.S_mo_267527
import Mathlib
open Real OMA.S_mo_267527

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267527.main) := by
  intro h
  let b : ContDiffBump (0 : ℝ) := ⟨π + 1, π + 2, by positivity, by linarith⟩
  let f := b.hasCompactSupport.toSchwartzMap b.contDiff
  obtain ⟨n, hn⟩ := (((h f).tendsto_atTop_zero.comp (strictMono_mul_left_of_pos two_pos).tendsto_atTop).eventually (gt_mem_nhds (show 0 < 2 / π by positivity))).exists
  have e : ∫ x in 0..π, f x * sin ((2 * (n : ℝ) + 1) * x) = ∫ x in 0..π, sin ((2 * (n : ℝ) + 1) * x) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [Set.uIcc_of_le pi_pos.le] at hx
      simp [f, b.one_of_mem_closedBall (show x ∈ Metric.closedBall 0 (π + 1) by simp [abs_of_nonneg hx.1]; linarith [hx.2])]
  have c := Real.cos_nat_mul_pi (2 * n + 1)
  norm_num at c
  norm_num [Function.comp, term] at hn
  rw [e, intervalIntegral.integral_comp_mul_left sin (by positivity)] at hn
  simp [c, pow_succ, pow_mul] at hn
  field_simp at hn
  rw [sq_sqrt zero_le_two, sq_sqrt pi_pos.le] at hn
  nlinarith [pi_pos, sq_nonneg (2 * (n : ℝ) + 1)]

