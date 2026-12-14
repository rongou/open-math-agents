import OMAReductions.R_oeis_a060324_R2_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a060324_R2_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨239, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨89, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨73, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ n : ℕ, 6501 ≤ n → n ≤ 7000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ n : ℕ, 7501 ≤ n → n ≤ 8000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨67, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨149, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)

end OMA.Sol_oeis_a060324_R2_H2_R1_H2

open OMA.Sol_oeis_a060324_R2_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a060324_R2_H2_R1.H2 := by
  intro n h1 h2 x0
  by_cases c5001 : n ≤ 5500
  · exact C5001 n (by omega) c5001 x0
  by_cases c5501 : n ≤ 6000
  · exact C5501 n (by omega) c5501 x0
  by_cases c6001 : n ≤ 6500
  · exact C6001 n (by omega) c6001 x0
  by_cases c6501 : n ≤ 7000
  · exact C6501 n (by omega) c6501 x0
  by_cases c7001 : n ≤ 7500
  · exact C7001 n (by omega) c7001 x0
  exact C7501 n (by omega) h2 x0
