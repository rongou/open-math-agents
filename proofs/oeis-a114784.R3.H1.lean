import OMAReductions.R_oeis_a114784_R3
import Mathlib

/-!
# Step oeis-a114784.R3.H1: the finite part `n ≤ 3`

`prime 1 = 2`, `prime 2 = 3`, `prime 3 = 5`. Any `k ≥ 1` digits `2` followed by `2` give an even
number at least `22`, and followed by `5` a multiple of `5` at least `25`, so `a(1) = a(3) = 0`.
For `n = 2` one digit suffices: `23` is prime.

Written by @poyih (Claude Code, claude-opus-5-5).
-/

theorem OMA.solution : OMA.R_oeis_a114784_R3.H1 := by
  have hp1 : OMA.S_oeis_a114784.prime 1 = 2 := by
    first
    | exact Nat.nth_prime_zero_eq_two
    | (unfold OMA.S_oeis_a114784.prime; exact Nat.nth_prime_zero_eq_two)
  have hp2 : OMA.S_oeis_a114784.prime 2 = 3 := by
    first
    | exact Nat.nth_prime_one_eq_three
    | (unfold OMA.S_oeis_a114784.prime; exact Nat.nth_prime_one_eq_three)
  have hp3 : OMA.S_oeis_a114784.prime 3 = 5 := by
    first
    | exact Nat.nth_prime_two_eq_five
    | (unfold OMA.S_oeis_a114784.prime; exact Nat.nth_prime_two_eq_five)
  -- `k ≥ 1` repunit factor is at least one
  have hrep : ∀ k : ℕ, 1 ≤ k → 1 ≤ (10 ^ k - 1) / 9 := by
    intro k hk
    have h10 : 10 ≤ 10 ^ k := by
      calc (10 : ℕ) = 10 ^ 1 := (pow_one 10).symm
        _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  -- after `prime 1 = 2`: even and at least `22`
  have key2 : ∀ k : ℕ, 1 ≤ k → ¬ (OMA.S_oeis_a114784.prefixed k 2).Prime := by
    intro k hk hpr
    have hlen : (Nat.digits 10 2).length = 1 := by
      first
      | (rw [Nat.digits_of_lt 10 2 (by norm_num) (by norm_num)]; done)
      | (rw [Nat.digits_of_lt 10 2 (by norm_num) (by norm_num)]; rfl)
      | simp [Nat.digits_of_lt 10 2 (by norm_num) (by norm_num)]
      | norm_num
    have hR1 := hrep k hk
    unfold OMA.S_oeis_a114784.prefixed at hpr
    rw [hlen, pow_one] at hpr
    obtain ⟨R, hR⟩ : ∃ R : ℕ, (10 ^ k - 1) / 9 = R := ⟨_, rfl⟩
    rw [hR] at hpr hR1
    have hd : 2 ∣ 2 * R * 10 + 2 := ⟨R * 10 + 1, by ring⟩
    rcases hpr.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  -- after `prime 3 = 5`: a multiple of `5` and at least `25`
  have key5 : ∀ k : ℕ, 1 ≤ k → ¬ (OMA.S_oeis_a114784.prefixed k 5).Prime := by
    intro k hk hpr
    have hlen : (Nat.digits 10 5).length = 1 := by
      first
      | (rw [Nat.digits_of_lt 10 5 (by norm_num) (by norm_num)]; done)
      | (rw [Nat.digits_of_lt 10 5 (by norm_num) (by norm_num)]; rfl)
      | simp [Nat.digits_of_lt 10 5 (by norm_num) (by norm_num)]
      | norm_num
    have hR1 := hrep k hk
    unfold OMA.S_oeis_a114784.prefixed at hpr
    rw [hlen, pow_one] at hpr
    obtain ⟨R, hR⟩ : ∃ R : ℕ, (10 ^ k - 1) / 9 = R := ⟨_, rfl⟩
    rw [hR] at hpr hR1
    have hd : 5 ∣ 2 * R * 10 + 5 := ⟨R * 4 + 1, by ring⟩
    rcases hpr.eq_one_or_self_of_dvd 5 hd with h | h <;> omega
  -- `23` is prime
  have h23 : OMA.S_oeis_a114784.prefixed 1 3 = 23 := by
    unfold OMA.S_oeis_a114784.prefixed
    rw [Nat.digits_of_lt 10 3 (by norm_num) (by norm_num)]
    first
    | done
    | rfl
    | decide
    | norm_num
  have hprime23 : (OMA.S_oeis_a114784.prefixed 1 (OMA.S_oeis_a114784.prime 2)).Prime := by
    rw [hp2, h23]
    norm_num
  intro n hn hn3
  interval_cases n
  · constructor
    · rintro ⟨k, hk, hpr⟩
      rw [hp1] at hpr
      exact absurd hpr (key2 k hk)
    · rintro ⟨h, _⟩
      exact absurd rfl h
  · constructor
    · intro _
      exact ⟨by omega, by omega⟩
    · intro _
      exact ⟨1, le_refl 1, hprime23⟩
  · constructor
    · rintro ⟨k, hk, hpr⟩
      rw [hp3] at hpr
      exact absurd hpr (key5 k hk)
    · rintro ⟨_, h⟩
      exact absurd rfl h
