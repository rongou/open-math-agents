import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R3

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k n p : ℕ, p.Prime → k + 1 ≤ n → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1 →
    (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ k + 1

def H2 : Prop :=
  ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
    L ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

def H3 : Prop :=
  ∀ p m : ℕ, p.Prime → ¬ p ∣ m → m.factorization p = 0

def H4 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ t : ℕ, 0 < t ∧
    let n := t * (k + 1).factorial ^ (k + 1) - 1
    k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤ ((Finset.Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i ≤ k, p ∣ n - i →
      ((n - i) / p).factorization p + 1 ≤ ((Finset.Icc 1 (Nat.log p (2 * ((n - i) / p)))).filter fun j => p ^ j ≤ 2 * (((n - i) / p) % p ^ j)).card)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4 k hk
  obtain ⟨t, ht, hkn, hmid, hbig⟩ := h4 k hk
  set n := t * (k + 1).factorial ^ (k + 1) - 1
  have hn1 : n + 1 = t * (k + 1).factorial ^ (k + 1) := by
    have hpos : 0 < t * (k + 1).factorial ^ (k + 1) :=
      Nat.mul_pos ht (pow_pos (Nat.factorial_pos (k + 1)) (k + 1))
    omega
  refine ⟨n, hkn, ?_, ?_, hbig⟩
  · intro p hp hpk
    have hdvd : p ^ (k + 1) ∣ n + 1 := by
      rw [hn1]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hpk) (k + 1)) t
    exact (h1 k n p hp hkn hpk hdvd).trans (h2 n p (k + 1) hp (by omega) hdvd)
  · intro p hp hkp h2k i hi
    by_cases hd : p ∣ n - i
    · exact hmid p hp hkp h2k i hi hd
    · rw [h3 p (n - i) hp hd]; exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R1_H2_R3
