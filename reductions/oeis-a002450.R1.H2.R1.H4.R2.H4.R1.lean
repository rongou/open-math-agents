import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R2
import Mathlib
/-! Compress the initial odd run, with a final halving in one residue class. -/

-- Source: reductions/oeis-a002450.R1.H2.R1.H4.R2.lean

namespace OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H4_R1

open OMA.S_oeis_a002450

private lemma c_odd (x : ℕ) (h : x % 2 = 1) : collatz x = 3 * x + 1 := by
  simp [collatz, h]

private lemma c_even (x : ℕ) (h : x % 2 = 0) : collatz x = x / 2 := by
  simp [collatz, h]

private lemma step2 (y : ℕ) (hy : 1 ≤ y) : collatz^[2] (2 * y - 1) = 3 * y - 1 := by
  have e1 : collatz (2 * y - 1) = 3 * (2 * y - 1) + 1 := c_odd _ (by omega)
  have e2 : collatz (3 * (2 * y - 1) + 1) = (3 * (2 * y - 1) + 1) / 2 :=
    c_even _ (by omega)
  show collatz (collatz (2 * y - 1)) = 3 * y - 1
  rw [e1, e2]
  omega

private lemma jump (k : ℕ) :
    ∀ a : ℕ, 1 ≤ a → collatz^[2 * k] (2 ^ k * a - 1) = 3 ^ k * a - 1 := by
  induction k with
  | zero =>
    intro a ha
    simp
  | succ k ih =>
    intro a ha
    have hpos : 1 ≤ 2 ^ k * a := Nat.mul_pos (pow_pos (by norm_num) k) ha
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply]
    rw [show (2 : ℕ) ^ (k + 1) * a = 2 * (2 ^ k * a) by ring]
    rw [step2 (2 ^ k * a) hpos]
    rw [show 3 * (2 ^ k * a) = 2 ^ k * (3 * a) by ring, ih (3 * a) (by omega)]
    rw [show (3 : ℕ) ^ k * (3 * a) = 3 ^ (k + 1) * a by ring]

/-- Residue 511 mod 512 (n = 512c - 1), after the 18-step affine jump. -/
def H1 : Prop := ∀ c : ℕ, 1 ≤ c → ∃ t : ℕ, collatz^[t] (19683 * c - 1) < 512 * c - 1

/-- Residue 255 mod 512 (n = 512b + 255), after the 17-step affine jump. -/
def H2 : Prop := ∀ b : ℕ, ∃ t : ℕ, collatz^[t] (6561 * b + 3280) < 512 * b + 255

theorem main : H1 → H2 → OMA.R_oeis_a002450_R1_H2_R1_H4_R2.H4 := by
  intro h1 h2 n hn ho hmem
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
  have h256 : n % 256 = 255 := by omega
  rcases (by omega : n % 512 = 511 ∨ n % 512 = 255) with h | h
  · obtain ⟨c, hc, hn'⟩ : ∃ c, 1 ≤ c ∧ n = 512 * c - 1 :=
      ⟨n / 512 + 1, by omega, by omega⟩
    have j := jump 9 c hc
    have e : (2 : ℕ) ^ 9 * c - 1 = 512 * c - 1 := by norm_num
    have e' : (3 : ℕ) ^ 9 * c - 1 = 19683 * c - 1 := by norm_num
    rw [e, e'] at j
    obtain ⟨t, ht⟩ := h1 c hc
    refine ⟨t + 2 * 9, ?_⟩
    rw [Function.iterate_add_apply, hn', j]
    exact ht
  · obtain ⟨b, hn'⟩ : ∃ b, n = 512 * b + 255 := ⟨n / 512, by omega⟩
    have j := jump 8 (2 * b + 1) (by omega)
    have e : (2 : ℕ) ^ 8 * (2 * b + 1) - 1 = 512 * b + 255 := by
      have h8 : (2 : ℕ) ^ 8 * (2 * b + 1) = 512 * b + 256 := by ring
      omega
    have e' : (3 : ℕ) ^ 8 * (2 * b + 1) - 1 = 2 * (6561 * b + 3280) := by
      have h8 : (3 : ℕ) ^ 8 * (2 * b + 1) = 13122 * b + 6561 := by ring
      omega
    rw [e, e'] at j
    have hstep : collatz^[1] (2 * (6561 * b + 3280)) = 6561 * b + 3280 := by
      rw [Function.iterate_one, c_even _ (by omega)]
      omega
    obtain ⟨t, ht⟩ := h2 b
    refine ⟨t + 1 + 2 * 8, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hn', j, hstep]
    exact ht

end OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H4_R1
