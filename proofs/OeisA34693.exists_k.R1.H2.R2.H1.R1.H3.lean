import OMAReductions.R_OeisA34693_exists_k_R1_H2_R2_H1_R1

namespace OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ m : ℕ, 6001 ≤ m → m ≤ 6500 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ m : ℕ, 6501 ≤ m → m ≤ 7000 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨32, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ m : ℕ, 7001 ≤ m → m ≤ 7500 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨22, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ m : ℕ, 7501 ≤ m → m ≤ 8000 → m % 2 = 1 → 
    ∃ j : ℕ, 2 * j < m ∧ (2 * m * j + 1).Prime := by
  intro m h1 h2 x0
  interval_cases m
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨21, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨25, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨17, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨15, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨9, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨10, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨16, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact absurd x0 (by decide)

end OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H3

open OMA.Sol_OeisA34693_exists_k_R1_H2_R2_H1_R1_H3 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1_H2_R2_H1_R1.H3 := by
  intro m h1 h2 x0
  by_cases c6001 : m ≤ 6500
  · exact C6001 m (by omega) c6001 x0
  by_cases c6501 : m ≤ 7000
  · exact C6501 m (by omega) c6501 x0
  by_cases c7001 : m ≤ 7500
  · exact C7001 m (by omega) c7001 x0
  exact C7501 m (by omega) h2 x0
