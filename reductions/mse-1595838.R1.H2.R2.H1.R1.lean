import OMAReductions.R_mse_1595838_R1_H2_R2
import Mathlib

-- Source: reductions/mse-1595838.R1.H2.R2.lean
namespace OMA.R_mse_1595838_R1_H2_R2_H1_R1

open Nat

private lemma half (a : ℕ) (ev : Even a) : 2 * a.totient ≤ a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases pos : a = 0
    · simp [pos]
    obtain ⟨b,rfl⟩ := even_iff_two_dvd.mp ev
    rcases Nat.even_or_odd b with hb | hb
    · rw [Nat.totient_two_mul_of_even hb]
      exact Nat.mul_le_mul_left 2 (ih b (by omega) hb)
    · rw [Nat.totient_two_mul_of_odd hb]
      exact Nat.mul_le_mul_left 2 (Nat.totient_le b)

private lemma ratio (n : ℕ) (hn : 8 < n) :
    3 * fib n ≤ 2 * fib (n+1) ∧ fib (n+1) + 2 < 2 * fib n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  have eq : n = k + 2 := by omega
  clear hk
  subst n
  have a : 3 ≤ fib k := (by decide : 3 ≤ fib 4).trans (Nat.fib_mono (by omega))
  have b : fib k ≤ fib (k+1) := Nat.fib_le_fib_succ
  have c : fib (k+2) = fib k + fib (k+1) := Nat.fib_add_two
  have d : fib (k+2+1) = fib (k+1) + fib (k+2) := Nat.fib_add_two
  omega

def H1 : Prop := ∀ n : ℕ, 8 < n → Even (fib (n+1)) → ¬ (fib n).Prime →
  (fib n).totient ≠ (fib (n+1)).totient

def H2 : Prop := ∀ n : ℕ, 8 < n → Odd (fib (n+1)) →
  (∀ p k : ℕ, p.Prime → fib (n+1) ≠ p^(k+1)) →
  (fib n).totient ≠ (fib (n+1)).totient

theorem main : H1 → H2 → OMA.R_mse_1595838_R1_H2_R2.H1 := by
  intro evenCase oddCase n hn
  obtain ⟨lower,upper⟩ := ratio n hn
  rcases Nat.even_or_odd (fib (n+1)) with ev | od
  · by_cases prime : (fib n).Prime
    · rw [Nat.totient_prime prime]
      have := half _ ev
      omega
    exact evenCase n hn ev prime
  · by_cases no : ∀ p k : ℕ, p.Prime → fib (n+1) ≠ p^(k+1)
    · exact oddCase n hn od no
    push Not at no
    obtain ⟨p,k,hp,eq⟩ := no
    have ne : p ≠ 2 := by
      intro bad
      apply od.not_two_dvd_nat
      rw [eq, bad, pow_succ]
      exact dvd_mul_left _ _
    have large := hp.two_le
    have bound : 2 * fib (n+1) ≤ 3 * (fib (n+1)).totient := by
      rw [eq, Nat.totient_prime_pow_succ hp, pow_succ]
      have h := Nat.mul_le_mul_left (p^k) (show 2*p ≤ 3*(p-1) by omega)
      nlinarith only [h]
    have gt : 1 < fib n := (by decide : 1 < fib 3).trans_le (Nat.fib_mono (by omega))
    have := Nat.totient_lt _ gt
    omega

end OMA.R_mse_1595838_R1_H2_R2_H1_R1
