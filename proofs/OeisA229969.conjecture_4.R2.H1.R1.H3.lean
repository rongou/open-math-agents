import OMAReductions.R_OeisA229969_conjecture_4_R2_H1_R1
import Mathlib

namespace OMA.Sol_OeisA229969_conjecture_4_R2_H1_R1_H3


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1301 : ∀ n : ℕ, 1301 ≤ n → n ≤ 1800 → n % 5 ≠ 3 → 
    ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨68, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨96, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨48, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨506, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨429, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨48, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨140, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨54, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨105, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨54, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨338, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨75, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨69, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨44, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨114, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨210, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨105, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨140, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨56, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨90, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨114, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨119, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨116, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end OMA.Sol_OeisA229969_conjecture_4_R2_H1_R1_H3

open OMA.Sol_OeisA229969_conjecture_4_R2_H1_R1_H3 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H1_R1.H3 := by
  intro n h1 h2 x0
  exact C1301 n (by omega) h2 x0
