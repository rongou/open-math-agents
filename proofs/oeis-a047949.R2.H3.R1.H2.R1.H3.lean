import OMAReductions.R_oeis_a047949_R2_H3_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C40001 : ∀ n : ℕ, 40001 ≤ n → n ≤ 40500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨384, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨202, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨152, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨130, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨118, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨94, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨408, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C40501 : ∀ n : ℕ, 40501 ≤ n → n ≤ 41000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨158, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨312, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C41001 : ∀ n : ℕ, 41001 ≤ n → n ≤ 41500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨148, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨246, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨258, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨200, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨122, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨194, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C41501 : ∀ n : ℕ, 41501 ≤ n → n ≤ 42000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨276, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨324, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨116, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C42001 : ∀ n : ℕ, 42001 ≤ n → n ≤ 42500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C42501 : ∀ n : ℕ, 42501 ≤ n → n ≤ 43000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨106, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨142, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨172, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C43001 : ∀ n : ℕ, 43001 ≤ n → n ≤ 43500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨130, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨420, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨318, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨190, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨94, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨166, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨300, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨270, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨246, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨134, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨264, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨146, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨246, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨160, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨420, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨106, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨276, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C43501 : ∀ n : ℕ, 43501 ≤ n → n ≤ 44000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨228, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨100, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨130, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨136, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨160, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨270, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C44001 : ∀ n : ℕ, 44001 ≤ n → n ≤ 44500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨354, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨270, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C44501 : ∀ n : ℕ, 44501 ≤ n → n ≤ 45000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨258, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨294, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C45001 : ∀ n : ℕ, 45001 ≤ n → n ≤ 45500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨318, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨122, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨378, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨258, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨228, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨372, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨154, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨100, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C45501 : ∀ n : ℕ, 45501 ≤ n → n ≤ 46000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨258, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨282, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨124, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨312, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨258, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨172, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨264, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨100, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨94, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C46001 : ∀ n : ℕ, 46001 ≤ n → n ≤ 46500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨276, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨94, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨312, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨264, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨228, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨324, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C46501 : ∀ n : ℕ, 46501 ≤ n → n ≤ 47000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨116, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨116, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨260, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨264, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨142, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨154, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C47001 : ∀ n : ℕ, 47001 ≤ n → n ≤ 47500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨148, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨384, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨100, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨270, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨450, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨282, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C47501 : ∀ n : ℕ, 47501 ≤ n → n ≤ 48000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨228, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨118, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C48001 : ∀ n : ℕ, 48001 ≤ n → n ≤ 48500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨246, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨154, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨282, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨152, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨106, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨170, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨294, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C48501 : ∀ n : ℕ, 48501 ≤ n → n ≤ 49000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨94, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨258, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨116, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C49001 : ∀ n : ℕ, 49001 ≤ n → n ≤ 49500 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨468, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨94, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨122, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C49501 : ∀ n : ℕ, 49501 ≤ n → n ≤ 50000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨100, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)

end OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H3

open OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a047949_R2_H3_R1_H2_R1.H3 := by
  intro n h1 h2 x0 x1
  by_cases c40001 : n ≤ 40500
  · exact C40001 n (by omega) c40001 x0 x1
  by_cases c40501 : n ≤ 41000
  · exact C40501 n (by omega) c40501 x0 x1
  by_cases c41001 : n ≤ 41500
  · exact C41001 n (by omega) c41001 x0 x1
  by_cases c41501 : n ≤ 42000
  · exact C41501 n (by omega) c41501 x0 x1
  by_cases c42001 : n ≤ 42500
  · exact C42001 n (by omega) c42001 x0 x1
  by_cases c42501 : n ≤ 43000
  · exact C42501 n (by omega) c42501 x0 x1
  by_cases c43001 : n ≤ 43500
  · exact C43001 n (by omega) c43001 x0 x1
  by_cases c43501 : n ≤ 44000
  · exact C43501 n (by omega) c43501 x0 x1
  by_cases c44001 : n ≤ 44500
  · exact C44001 n (by omega) c44001 x0 x1
  by_cases c44501 : n ≤ 45000
  · exact C44501 n (by omega) c44501 x0 x1
  by_cases c45001 : n ≤ 45500
  · exact C45001 n (by omega) c45001 x0 x1
  by_cases c45501 : n ≤ 46000
  · exact C45501 n (by omega) c45501 x0 x1
  by_cases c46001 : n ≤ 46500
  · exact C46001 n (by omega) c46001 x0 x1
  by_cases c46501 : n ≤ 47000
  · exact C46501 n (by omega) c46501 x0 x1
  by_cases c47001 : n ≤ 47500
  · exact C47001 n (by omega) c47001 x0 x1
  by_cases c47501 : n ≤ 48000
  · exact C47501 n (by omega) c47501 x0 x1
  by_cases c48001 : n ≤ 48500
  · exact C48001 n (by omega) c48001 x0 x1
  by_cases c48501 : n ≤ 49000
  · exact C48501 n (by omega) c48501 x0 x1
  by_cases c49001 : n ≤ 49500
  · exact C49001 n (by omega) c49001 x0 x1
  exact C49501 n (by omega) h2 x0 x1
