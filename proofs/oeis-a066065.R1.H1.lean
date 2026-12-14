import OMAReductions.R_oeis_a066065_R1
import Mathlib

open OMA.S_oeis_a066065 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a066065_R1.H1 := by
  intro p hp h1 h2
  interval_cases p
  · exact ⟨3, by norm_num, by norm_num, by rw [show concat 5 3 = 53 by decide +kernel]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by rw [show concat 7 3 = 73 by decide +kernel]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by rw [show concat 11 3 = 113 by decide +kernel]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨7, by norm_num, by norm_num, by rw [show concat 13 7 = 137 by decide +kernel]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by rw [show concat 17 3 = 173 by decide +kernel]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by rw [show concat 19 3 = 193 by decide +kernel]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by rw [show concat 23 3 = 233 by decide +kernel]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by rw [show concat 29 3 = 293 by decide +kernel]; norm_num⟩
  · exact absurd hp (by norm_num)
  · exact ⟨3, by norm_num, by norm_num, by rw [show concat 31 3 = 313 by decide +kernel]; norm_num⟩
