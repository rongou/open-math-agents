import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R3.H2.R1
-- The class is empty, so A = 0 works: a is an odd multiple of 2984, so 2^2984 + 1 divides 2^a + 1.
-- Forced simple primes of n: 1167799 <- 878184847 <- 54447460513 (prime factor of 2^2984 + 1).
-- Contradiction: 5 ^ 2 divides 1167799 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem lcert {p : ℕ} (a : ZMod p) (L : List ℕ) (h : p - 1 = L.prod) (h1 : a ^ (p - 1) = 1)
    (hL : ∀ q ∈ L, q.Prime) (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

theorem prime_54447460513 : Nat.Prime 54447460513 :=
  lcert 11 [2, 2, 2, 2, 2, 3, 373, 1520539] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

theorem prime_878184847 : Nat.Prime 878184847 :=
  lcert 3 [2, 3, 3, 7, 11, 11, 57601] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

/-- `a` is not an odd multiple of `2984` when a power of `3` is the only repeated odd prime power. -/
theorem k_d2984 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2984 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 2984 = (2 ^ 200) ^ 14 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 14 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g54447460513 : 54447460513 ∈ P :=
    S2 54447460513 prime_54447460513 (by norm_num) (hnz (by norm_num)) (R 54447460513 (by norm_num))
  have g878184847 : 878184847 ∈ P :=
    S1 878184847 prime_878184847 (by norm_num) (hnz (by norm_num)) 54447460513 g54447460513 (by norm_num)
  have g1167799 : 1167799 ∈ P :=
    S1 1167799 (by norm_num) (by norm_num) (hnz (by norm_num)) 878184847 g878184847 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1167799 g1167799 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R3_H2_R1.H1 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 2984) = 2984 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d2984 hP E (two_pow_add_one_dvd_of_odd_mul (d := 2984) hD)
