import OMAReductions.R_oeis_a060324_R2_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a060324_R2_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ n : ℕ, 8001 ≤ n → n ≤ 8500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
theorem C8501 : ∀ n : ℕ, 8501 ≤ n → n ≤ 9000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨113, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9001 : ∀ n : ℕ, 9001 ≤ n → n ≤ 9500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9501 : ∀ n : ℕ, 9501 ≤ n → n ≤ 10000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨107, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨61, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨71, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨79, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨37, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10001 : ∀ n : ℕ, 10001 ≤ n → n ≤ 10500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n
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
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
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
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨137, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨101, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10501 : ∀ n : ℕ, 10501 ≤ n → n ≤ 11000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨43, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨71, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨31, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨53, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨59, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨47, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨41, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨23, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨83, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨3, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by unfold OMA.S_oeis_a060324.Good; exact ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)

end OMA.Sol_oeis_a060324_R2_H2_R1_H3

open OMA.Sol_oeis_a060324_R2_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a060324_R2_H2_R1.H3 := by
  intro n h1 h2 x0
  by_cases c8001 : n ≤ 8500
  · exact C8001 n (by omega) c8001 x0
  by_cases c8501 : n ≤ 9000
  · exact C8501 n (by omega) c8501 x0
  by_cases c9001 : n ≤ 9500
  · exact C9001 n (by omega) c9001 x0
  by_cases c9501 : n ≤ 10000
  · exact C9501 n (by omega) c9501 x0
  by_cases c10001 : n ≤ 10500
  · exact C10001 n (by omega) c10001 x0
  exact C10501 n (by omega) h2 x0
