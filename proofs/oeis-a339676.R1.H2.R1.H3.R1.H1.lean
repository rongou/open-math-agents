import OMAReductions.R_oeis_a339676_R1_H2_R1_H3_R1
import Mathlib

open OMA OMA.S_oeis_a339676

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a339676_R1_H2_R1_H3_R1.H1 := by
  intro n k hn hn' hk hk'
  have h₁ : 2 ≤ n := by omega
  have h₂ : n ≤ 25 := by omega
  have h₃ : 13 ≤ k := by omega
  have h₄ : k ≤ 22 := by omega
  have hₙ : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 := by
    omega
  have hₖ : k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 := by
    omega
  rcases hₙ with hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ | hₙ <;>
  rcases hₖ with hₖ | hₖ | hₖ | hₖ | hₖ | hₖ | hₖ | hₖ | hₖ | hₖ <;>
  rw [hₙ, hₖ] <;> simp_all [IsPalindrome] <;> norm_num
