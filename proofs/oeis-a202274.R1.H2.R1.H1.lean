import OMAReductions.R_oeis_a202274_R1_H2_R1
import Mathlib

open Finset

theorem oma_a202274_geom_mod_four_one (p : ℕ) (hp : p % 4 = 1) (n : ℕ) :
    (∑ k ∈ range n, p ^ k) % 4 = n % 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h := Nat.pow_mod p n 4
    rw [hp, one_pow] at h
    omega

theorem oma_a202274_geom_mod_four_three (p : ℕ) (hp : p % 4 = 3) (n : ℕ) :
    (∑ k ∈ range (2 * n + 1), p ^ k) % 4 = 1 ∧ p ^ (2 * n) % 4 = 1 := by
  have step : ∀ k : ℕ, p ^ (k + 1) % 4 = (p ^ k % 4) * 3 % 4 := by
    intro k
    rw [pow_succ, Nat.mul_mod, hp]
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e1 : 2 * (n + 1) + 1 = 2 * n + 2 + 1 := by ring
    have e2 : 2 * (n + 1) = 2 * n + 2 := by ring
    have s1 : p ^ (2 * n + 1) % 4 = p ^ (2 * n) % 4 * 3 % 4 := step (2 * n)
    have s2 : p ^ (2 * n + 2) % 4 = p ^ (2 * n + 1) % 4 * 3 % 4 := step (2 * n + 1)
    rw [e1, e2, sum_range_succ, sum_range_succ]
    omega

theorem OMA.solution : OMA.R_oeis_a202274_R1_H2_R1.H1 := by
  intro p e m hp hodd he he4 hcase hs
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at hs
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    rcases hodd with ⟨t, rfl⟩; omega
  have hp2 := hp.two_le
  have hmod : (∑ k ∈ range (e + 1), p ^ k) % 4 = 1 := by
    rcases hp4 with h1 | h3
    · have h0 : e % 4 = 0 := by omega
      rw [oma_a202274_geom_mod_four_one p h1 (e + 1)]
      omega
    · obtain ⟨n, rfl⟩ := he
      have hn : n + n + 1 = 2 * n + 1 := by ring
      rw [hn]
      exact (oma_a202274_geom_mod_four_three p h3 n).1
  have hlb : p ≤ ∑ k ∈ range (e + 1), p ^ k := by
    have h := Finset.single_le_sum (f := fun k => p ^ k) (s := range (e + 1))
      (fun i _ => Nat.zero_le (p ^ i)) (Finset.mem_range.mpr (show 1 < e + 1 by omega))
    simpa using h
  generalize hS : ∑ k ∈ range (e + 1), p ^ k = S at hs hmod hlb
  rcases m with _ | _ | m
  · simp at hs
    omega
  · simp at hs
    omega
  · have h4 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by ring
    rw [h4] at hs
    omega
