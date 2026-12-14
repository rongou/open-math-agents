import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H3_R1
import Mathlib

namespace OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H1


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4500 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨194, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨158, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨200, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ n : ℕ, 4501 ≤ n → n ≤ 5000 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨230, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨228, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨194, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨158, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨194, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨270, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨224, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨194, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨228, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨200, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ n : ℕ, 6501 ≤ n → n ≤ 7000 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7500 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨354, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ n : ℕ, 7501 ≤ n → n ≤ 8000 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨228, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨224, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨200, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)

end OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H1

open OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H1 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H3_R1.H1 := by
  intro n h1 h2 x0
  by_cases c4001 : n ≤ 4500
  · exact C4001 n (by omega) c4001 x0
  by_cases c4501 : n ≤ 5000
  · exact C4501 n (by omega) c4501 x0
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
