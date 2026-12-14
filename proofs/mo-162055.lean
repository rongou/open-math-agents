import OMAStatements.S_mo_162055
import Mathlib
open OMA.S_mo_162055
theorem OMA.solution : type_of% @OMA.S_mo_162055.main := by
  refine ⟨fun z hz g ⟨ha, hb, hc⟩ => ⟨ha, ?_, by simpa [action, hz] using hc⟩, fun g ⟨ha, hb, hc⟩ => ?_, !![0, 1; 1, 0], by simp [p], ?_⟩
  · simp [action, Complex.inv_def, hz, hb, mul_comm]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [action, ha, hb, show (-1 : ℂ) ^ 3 = -1 by norm_num]
  rintro ⟨A, B, hX, hA, hB⟩
  have ha := congr_fun₂ (hA 2 two_ne_zero) 0 1
  have hb := congr_fun₂ (hB 2 two_ne_zero) 0 1
  have h := congr_fun₂ hX 0 1
  norm_num [action] at ha hb h
  simp [ha, hb] at h
