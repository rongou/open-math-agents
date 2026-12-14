import OMAReductions.R_OeisA229969_conjecture_4_R2_H2_R1
import Mathlib

namespace OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H3


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1301 : ∀ n : ℕ, 1301 ≤ n → n ≤ 1800 → n % 5 = 3 → 
    ∃ y : ℕ, 0 < y ∧ y < n - 6 ∧ (2 * y + 1).Prime ∧ (12 * y * (n - 6 - y) - 1).Prime ∧ (12 * y * (n - 6 - y) + 1).Prime := by
  intro n h1 h2 x0
  interval_cases n
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨210, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨405, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨306, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨120, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨245, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨320, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨330, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨315, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨96, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)

end OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H3

open OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H3 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H2_R1.H3 := by
  intro n h1 h2 x0
  exact C1301 n (by omega) h2 x0
