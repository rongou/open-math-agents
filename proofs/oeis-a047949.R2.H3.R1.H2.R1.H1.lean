import OMAReductions.R_oeis_a047949_R2_H3_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C20151 : ∀ n : ℕ, 20151 ≤ n → n ≤ 20650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨154, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨176, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C20651 : ∀ n : ℕ, 20651 ≤ n → n ≤ 21150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨154, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨94, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C21151 : ∀ n : ℕ, 21151 ≤ n → n ≤ 21650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨158, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨118, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C21651 : ∀ n : ℕ, 21651 ≤ n → n ≤ 22150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨100, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C22151 : ∀ n : ℕ, 22151 ≤ n → n ≤ 22650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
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
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C22651 : ∀ n : ℕ, 22651 ≤ n → n ≤ 23150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨432, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C23151 : ∀ n : ℕ, 23151 ≤ n → n ≤ 23650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨164, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨164, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨106, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C23651 : ∀ n : ℕ, 23651 ≤ n → n ≤ 24150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C24151 : ∀ n : ℕ, 24151 ≤ n → n ≤ 24650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨228, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨100, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨160, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨184, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨264, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨264, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨306, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨348, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨206, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨124, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨100, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨170, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C24651 : ∀ n : ℕ, 24651 ≤ n → n ≤ 25150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨176, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨118, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨288, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C25151 : ∀ n : ℕ, 25151 ≤ n → n ≤ 25650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨408, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨122, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨118, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨306, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C25651 : ∀ n : ℕ, 25651 ≤ n → n ≤ 26150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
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
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨228, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨360, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C26151 : ∀ n : ℕ, 26151 ≤ n → n ≤ 26650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨450, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨318, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨312, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨306, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C26651 : ∀ n : ℕ, 26651 ≤ n → n ≤ 27150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨306, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨172, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨294, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C27151 : ∀ n : ℕ, 27151 ≤ n → n ≤ 27650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨166, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨258, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨94, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨100, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨172, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨130, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨324, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨142, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨282, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨306, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨172, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨146, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨360, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨94, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C27651 : ∀ n : ℕ, 27651 ≤ n → n ≤ 28150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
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
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨116, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C28151 : ∀ n : ℕ, 28151 ≤ n → n ≤ 28650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨176, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨94, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨246, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C28651 : ∀ n : ℕ, 28651 ≤ n → n ≤ 29150 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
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
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨228, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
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
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C29151 : ∀ n : ℕ, 29151 ≤ n → n ≤ 29650 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨160, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨94, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨258, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C29651 : ∀ n : ℕ, 29651 ≤ n → n ≤ 30000 → 2 ≤ n → Odd n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨270, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨246, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨160, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨246, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨164, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨228, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨270, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨0, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)

end OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H1

open OMA.Sol_oeis_a047949_R2_H3_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a047949_R2_H3_R1_H2_R1.H1 := by
  intro n h1 h2 x0 x1
  by_cases c20151 : n ≤ 20650
  · exact C20151 n (by omega) c20151 x0 x1
  by_cases c20651 : n ≤ 21150
  · exact C20651 n (by omega) c20651 x0 x1
  by_cases c21151 : n ≤ 21650
  · exact C21151 n (by omega) c21151 x0 x1
  by_cases c21651 : n ≤ 22150
  · exact C21651 n (by omega) c21651 x0 x1
  by_cases c22151 : n ≤ 22650
  · exact C22151 n (by omega) c22151 x0 x1
  by_cases c22651 : n ≤ 23150
  · exact C22651 n (by omega) c22651 x0 x1
  by_cases c23151 : n ≤ 23650
  · exact C23151 n (by omega) c23151 x0 x1
  by_cases c23651 : n ≤ 24150
  · exact C23651 n (by omega) c23651 x0 x1
  by_cases c24151 : n ≤ 24650
  · exact C24151 n (by omega) c24151 x0 x1
  by_cases c24651 : n ≤ 25150
  · exact C24651 n (by omega) c24651 x0 x1
  by_cases c25151 : n ≤ 25650
  · exact C25151 n (by omega) c25151 x0 x1
  by_cases c25651 : n ≤ 26150
  · exact C25651 n (by omega) c25651 x0 x1
  by_cases c26151 : n ≤ 26650
  · exact C26151 n (by omega) c26151 x0 x1
  by_cases c26651 : n ≤ 27150
  · exact C26651 n (by omega) c26651 x0 x1
  by_cases c27151 : n ≤ 27650
  · exact C27151 n (by omega) c27151 x0 x1
  by_cases c27651 : n ≤ 28150
  · exact C27651 n (by omega) c27651 x0 x1
  by_cases c28151 : n ≤ 28650
  · exact C28151 n (by omega) c28151 x0 x1
  by_cases c28651 : n ≤ 29150
  · exact C28651 n (by omega) c28651 x0 x1
  by_cases c29151 : n ≤ 29650
  · exact C29151 n (by omega) c29151 x0 x1
  exact C29651 n (by omega) h2 x0 x1
