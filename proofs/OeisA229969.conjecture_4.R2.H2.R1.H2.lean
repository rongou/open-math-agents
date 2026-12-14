import OMAReductions.R_OeisA229969_conjecture_4_R2_H2_R1
import Mathlib

namespace OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C801 : ∀ n : ℕ, 801 ≤ n → n ≤ 1300 → n % 5 = 3 → 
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
  · exact ⟨125, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨200, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨116, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨56, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨116, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨56, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨146, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨326, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨146, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨86, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact absurd x0 (by decide)

end OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H2

open OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H2 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H2_R1.H2 := by
  intro n h1 h2 x0
  exact C801 n (by omega) h2 x0
