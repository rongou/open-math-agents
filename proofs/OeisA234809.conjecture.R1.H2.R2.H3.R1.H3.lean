import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H3_R1
import Mathlib

namespace OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H3


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12001 : ∀ n : ℕ, 12001 ≤ n → n ≤ 12500 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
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
  · exact ⟨270, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C12501 : ∀ n : ℕ, 12501 ≤ n → n ≤ 13000 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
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
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨354, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13001 : ∀ n : ℕ, 13001 ≤ n → n ≤ 13500 → Odd n → 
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
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨200, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨158, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨200, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨168, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨174, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C13501 : ∀ n : ℕ, 13501 ≤ n → n ≤ 14000 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨194, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨224, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨224, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨140, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14001 : ∀ n : ℕ, 14001 ≤ n → n ≤ 14500 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨168, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨174, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨200, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨270, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨74, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨198, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨200, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C14501 : ∀ n : ℕ, 14501 ≤ n → n ≤ 15000 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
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
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨228, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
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
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨158, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15001 : ∀ n : ℕ, 15001 ≤ n → n ≤ 15500 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨20, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨140, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨194, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨128, by norm_num, by norm_num, by norm_num, Or.inl ⟨7, by norm_num⟩⟩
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
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C15501 : ∀ n : ℕ, 15501 ≤ n → n ≤ 16000 → Odd n → 
    ∃ d : ℕ, 2 * d < n ∧ (n - d).Prime ∧ (2 * d + 1).Prime ∧ ((∃ j : ℕ, d = 2 ^ j) ∨ (3 ≤ d - 1 ∧ (d - 1).Prime)) := by
  intro n h1 h2 x0
  interval_cases n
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
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨510, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨90, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨98, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨200, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨54, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨48, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨14, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨18, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨30, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨138, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨168, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨2, by norm_num, by norm_num, by norm_num, Or.inl ⟨1, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨44, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨68, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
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
  · exact ⟨114, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨6, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd x0 (by decide)
  · exact ⟨8, by norm_num, by norm_num, by norm_num, Or.inl ⟨3, by norm_num⟩⟩
  · exact absurd x0 (by decide)

end OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H3

open OMA.Sol_OeisA234809_conjecture_R1_H2_R2_H3_R1_H3 in
theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H3_R1.H3 := by
  intro n h1 h2 x0
  by_cases c12001 : n ≤ 12500
  · exact C12001 n (by omega) c12001 x0
  by_cases c12501 : n ≤ 13000
  · exact C12501 n (by omega) c12501 x0
  by_cases c13001 : n ≤ 13500
  · exact C13001 n (by omega) c13001 x0
  by_cases c13501 : n ≤ 14000
  · exact C13501 n (by omega) c13501 x0
  by_cases c14001 : n ≤ 14500
  · exact C14001 n (by omega) c14001 x0
  by_cases c14501 : n ≤ 15000
  · exact C14501 n (by omega) c14501 x0
  by_cases c15001 : n ≤ 15500
  · exact C15001 n (by omega) c15001 x0
  exact C15501 n (by omega) h2 x0
