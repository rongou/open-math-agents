import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# Step H3 of reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1

Numerical bound `2 e^γ log(t-1)/t + 1/500 ≤ 33/100` on `[2, 11/5]`. With `u = t - 2 ∈ [0, 1/5]`,
the alternating log series with Mathlib's remainder bound gives
`log(1+u) ≤ u - u²/2 + u³/3 + (5/4) u⁴ ≤ 0.0841 (2+u)`; Mathlib's `γ < 2/3` and the Taylor bound
`exp(2/3) ≤ 1.948` give `2 e^γ ≤ 3.896`, and `3.896 · 0.0841 + 0.002 < 0.33`.
-/

open Filter Finset Real
open scoped Classical


lemma exp_two_thirds_le : Real.exp (2 / 3) ≤ 1.948 := by
  have h := Real.exp_bound' (x := 2 / 3) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  have hs : (∑ m ∈ Finset.range 7, ((2 : ℝ) / 3) ^ m / m.factorial) +
      ((2 : ℝ) / 3) ^ 7 * (7 + 1) / ((Nat.factorial 7 : ℝ) * 7) ≤ 1.948 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  linarith

lemma log_one_add_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 5) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 + 5 / 4 * u ^ 4 := by
  have habs : |(-u)| < 1 := by rw [abs_neg, abs_of_nonneg hu0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le habs 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, abs_of_nonneg hu0,
    sub_neg_eq_add] at h
  have h1 := (abs_le.mp h).2
  have h2 : u ^ (3 + 1) / (1 - u) ≤ 5 / 4 * u ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ u ^ 4 := by positivity
    nlinarith
  have e : (0 + (-u) ^ (0 + 1) / (0 + 1) + (-u) ^ (1 + 1) / (1 + 1) + (-u) ^ (2 + 1) / (2 + 1) : ℝ) =
      -u + u ^ 2 / 2 - u ^ 3 / 3 := by ring
  rw [add_comm (1 : ℝ) u] at h1 ⊢
  norm_num at h1
  nlinarith [h1, h2]

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro t ht2 ht
  set u := t - 2 with hu_def
  have hu0 : 0 ≤ u := by linarith
  have hu : u ≤ 1 / 5 := by linarith
  have ht1 : t - 1 = 1 + u := by rw [hu_def]; ring
  have hlog := log_one_add_le hu0 hu
  have hpoly : u - u ^ 2 / 2 + u ^ 3 / 3 + 5 / 4 * u ^ 4 ≤ 0.0841 * (2 + u) := by
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu), mul_nonneg (mul_nonneg hu0 hu0) (sub_nonneg.mpr hu),
      mul_nonneg (mul_nonneg (mul_nonneg hu0 hu0) hu0) (sub_nonneg.mpr hu)]
  have hlog0 : 0 ≤ Real.log (t - 1) := Real.log_nonneg (by linarith)
  have hγ : Real.exp eulerMascheroniConstant ≤ 1.948 :=
    (Real.exp_le_exp.mpr Real.eulerMascheroniConstant_lt_two_thirds.le).trans exp_two_thirds_le
  have hγ0 : 0 < Real.exp eulerMascheroniConstant := Real.exp_pos _
  have ht0 : 0 < t := by linarith
  have hkey : Real.log (t - 1) ≤ 0.0841 * t := by
    rw [ht1]
    have : 2 + u = t := by rw [hu_def]; ring
    rw [← this]
    linarith
  have h1 : 2 * Real.exp eulerMascheroniConstant * Real.log (t - 1) ≤ 2 * 1.948 * (0.0841 * t) := by
    apply mul_le_mul (by linarith) hkey hlog0 (by norm_num)
  have h2 : 2 * Real.exp eulerMascheroniConstant * Real.log (t - 1) / t ≤ 2 * 1.948 * 0.0841 := by
    rw [div_le_iff₀ ht0]
    linarith
  linarith
