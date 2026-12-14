import OMAStatements.S_mo_180550
import Mathlib
open OMA.S_mo_180550 Real Set
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180550.main) := by
  intro h
  have e := h (1/2) (by constructor <;> norm_num) (-1/2) (by constructor <;> norm_num) (by norm_num)
  unfold spectralGreen restrictedGreen at e
  norm_num at e
  have hs : 0 < sqrt 2 := sqrt_pos.2 (by norm_num)
  have harg : 1 / (sqrt 2 / 2) = sqrt 2 := by
    field_simp
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [show π * 2 / 4 = π / 2 by ring, sin_pi_div_two, abs_of_pos (div_pos hs (by norm_num)), harg] at e
  have ee := congrArg exp e
  have hs2 : sqrt 2 = 2 := by
    simpa [exp_log hs, exp_log (by norm_num : (0:ℝ) < 2)] using ee
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
