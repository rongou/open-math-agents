import OMAReductions.R_oeis_a366870_R1
import Mathlib

-- Step oeis-a366870.R1.H1: hypothesis H1 of reduction oeis-a366870.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter Topology
open OMA.S_oeis_a366870


open OMA.S_oeis_a366870
open Filter Topology

theorem OMA.solution : OMA.R_oeis_a366870_R1.H1 := by
  unfold OMA.R_oeis_a366870_R1.H1
  have hsqrt : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsqrt0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs : 0 ≤ OMA.S_oeis_a366870.slope := by
    unfold OMA.S_oeis_a366870.slope
    nlinarith
  have hpoly : OMA.S_oeis_a366870.slope^2 + 4 * OMA.S_oeis_a366870.slope - 4 = 0 := by
    unfold OMA.S_oeis_a366870.slope
    nlinarith
  have hfix : (4 + OMA.S_oeis_a366870.slope) / (5 + OMA.S_oeis_a366870.slope) = OMA.S_oeis_a366870.slope := by
    have h : 0 < 5 + OMA.S_oeis_a366870.slope := by linarith
    apply (div_eq_iff (ne_of_gt h)).2
    nlinarith
  have hc : ∀ n, 0 ≤ cf n := by
    intro n
    induction n with
    | zero => simp [cf]
    | succ n ih =>
      rw [cf]
      positivity
  have hstep : ∀ n, |cf (n+1) - OMA.S_oeis_a366870.slope| ≤ (1/2 : ℝ) * |cf n - OMA.S_oeis_a366870.slope| := by
    intro n
    have ha : 0 < 4 + cf n := by linarith [hc n]
    have hb : 0 < 5 + cf n := by linarith [hc n]
    have hd : 0 < 5 + OMA.S_oeis_a366870.slope := by linarith
    have he : cf (n+1) = (4 + cf n) / (5 + cf n) := by
      rw [cf]
      have hx : 0 < 1 + 1 / (4 + cf n) := by positivity
      field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hx]
      ring
    have hdiff : cf (n+1) - OMA.S_oeis_a366870.slope =
        (cf n - OMA.S_oeis_a366870.slope) / ((5 + cf n) * (5 + OMA.S_oeis_a366870.slope)) := by
      rw [he]
      calc
        _ = (4 + cf n) / (5 + cf n) -
              (4 + OMA.S_oeis_a366870.slope) / (5 + OMA.S_oeis_a366870.slope) := by rw [hfix]
        _ = _ := by
          field_simp [ne_of_gt hb, ne_of_gt hd]
          ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos hb hd)]
    have hden : (2 : ℝ) ≤ (5 + cf n) * (5 + OMA.S_oeis_a366870.slope) := by
      nlinarith [hc n, mul_nonneg (hc n) hs]
    calc
      _ ≤ |cf n - OMA.S_oeis_a366870.slope| / 2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hden
      _ = _ := by ring
  have hbound : ∀ n, |cf n - OMA.S_oeis_a366870.slope| ≤ (1/2 : ℝ)^n * |cf 0 - OMA.S_oeis_a366870.slope| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ ≤ (1/2 : ℝ) * |cf n - OMA.S_oeis_a366870.slope| := hstep n
        _ ≤ (1/2 : ℝ) * ((1/2 : ℝ)^n * |cf 0 - OMA.S_oeis_a366870.slope|) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  apply squeeze_zero (fun n => abs_nonneg _) hbound
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)).mul_const |cf 0 - OMA.S_oeis_a366870.slope|
