import OMAReductions.R_oeis_a333456_R1
import Mathlib

open OMA.S_oeis_a333456 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a333456_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, by norm_num, by decide +kernel⟩
  · exact ⟨2, by norm_num, by decide +kernel⟩
  · exact ⟨4, by norm_num, by decide +kernel⟩
  · exact ⟨6, by norm_num, by decide +kernel⟩
  · exact ⟨45, by norm_num, by decide +kernel⟩
  · exact ⟨12, by norm_num, by decide +kernel⟩
  · exact ⟨30, by norm_num, by decide +kernel⟩
  · exact ⟨24, by norm_num, by decide +kernel⟩
  · exact ⟨36, by norm_num, by decide +kernel⟩
  · exact ⟨84, by norm_num, by decide +kernel⟩
  · exact ⟨60, by norm_num, by decide +kernel⟩
  · exact ⟨72, by norm_num, by decide +kernel⟩
  · exact ⟨400, by norm_num, by decide +kernel⟩
  · exact ⟨144, by norm_num, by decide +kernel⟩
  · exact ⟨120, by norm_num, by decide +kernel⟩
  · exact ⟨216, by norm_num, by decide +kernel⟩
  · exact ⟨180, by norm_num, by decide +kernel⟩
  · exact ⟨240, by norm_num, by decide +kernel⟩
  · exact ⟨420, by norm_num, by decide +kernel⟩
  · exact ⟨504, by norm_num, by decide +kernel⟩
  · exact ⟨600, by norm_num, by decide +kernel⟩
  · exact ⟨960, by norm_num, by decide +kernel⟩
  · exact ⟨360, by norm_num, by decide +kernel⟩
  · exact ⟨900, by norm_num, by decide +kernel⟩
  · exact ⟨840, by norm_num, by decide +kernel⟩
  · exact ⟨1200, by norm_num, by decide +kernel⟩
  · exact ⟨1512, by norm_num, by decide +kernel⟩
  · exact ⟨720, by norm_num, by decide +kernel⟩
  · exact ⟨1620, by norm_num, by decide +kernel⟩
  · exact ⟨4500, by norm_num, by decide +kernel⟩
