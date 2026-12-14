import OMAReductions.R_mse_997604_R1_H1_R1
import Mathlib

/-!
# mse-997604.R1.H1.R1.H1: x/4 - x/(160 log x) is monotone on [2, ∞)

For 2 ≤ a ≤ b: b/(160 log b) ≤ b/(160 log a), and with q = 1/(160 log a) ≤ 1/4 we get
a/4 - a q ≤ b/4 - b q.
-/

theorem OMA.solution : OMA.R_mse_997604_R1_H1_R1.H1 := by
  intro a b ha hab
  have ha0 : 0 < a := by linarith
  have L1 := Real.log_two_gt_d9
  have hla : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) ha
  have hla0 : 0 < Real.log a := by linarith
  have hlab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have h1 : b / (160 * Real.log b) ≤ b / (160 * Real.log a) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  set q := 1 / (160 * Real.log a) with hq
  have hq4 : q ≤ 1 / 4 := by
    rw [hq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ea : a / (160 * Real.log a) = a * q := by rw [hq]; ring
  have eb : b / (160 * Real.log a) = b * q := by rw [hq]; ring
  rw [ea] at *
  rw [eb] at h1
  nlinarith
