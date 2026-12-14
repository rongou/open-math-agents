import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 2008, so 2^2008 + 1 divides 2^a + 1.
-- Forced simple primes of n: 577 <- 1153 <- 6917 <- 373517 <- 1494067 <- 143430431 <- 162572854498429799226432792434768268308737 (prime factor of 2^2008 + 1).
-- Contradiction: 17 ^ 2 divides 577 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem prime_143430431 : Nat.Prime 143430431 := L _ 19 [2, 5, 11, 13, 19, 5279]
@[simp] theorem c2 : Nat.Prime 1126551269 := L _ 2 [2, 2, 19, 131, 113153]
@[simp] theorem c3 : Nat.Prime 819892943 := L _ 5 [2, 11, 3121, 11941]
@[simp] theorem c4 : Nat.Prime 9046459 := L _ 2 [2, 3, 3, 3, 233, 719]
@[simp] theorem prime_162572854498429799226432792434768268308737 : Nat.Prime 162572854498429799226432792434768268308737 := L _ 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 67, 251, 2797, 23417, 9046459, 819892943, 1126551269]

/-- `a` is not an odd multiple of `2008` when a power of `3` is the only repeated odd prime power. -/
theorem k_d2008 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 2008 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 2008 = (2 ^ 200) ^ 10 * 2 ^ 8 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 10 * 2 ^ 8 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g162572854498429799226432792434768268308737 : 162572854498429799226432792434768268308737 ∈ P :=
    S2 162572854498429799226432792434768268308737 prime_162572854498429799226432792434768268308737 (by norm_num) (hnz (by norm_num)) (R 162572854498429799226432792434768268308737 (by norm_num))
  have g143430431 : 143430431 ∈ P :=
    S1 143430431 prime_143430431 (by norm_num) (hnz (by norm_num)) 162572854498429799226432792434768268308737 g162572854498429799226432792434768268308737 (by norm_num)
  have g1494067 : 1494067 ∈ P :=
    S1 1494067 (by norm_num) (by norm_num) (hnz (by norm_num)) 143430431 g143430431 (by norm_num)
  have g373517 : 373517 ∈ P :=
    S1 373517 (by norm_num) (by norm_num) (hnz (by norm_num)) 1494067 g1494067 (by norm_num)
  have g6917 : 6917 ∈ P :=
    S1 6917 (by norm_num) (by norm_num) (hnz (by norm_num)) 373517 g373517 (by norm_num)
  have g1153 : 1153 ∈ P :=
    S1 1153 (by norm_num) (by norm_num) (hnz (by norm_num)) 6917 g6917 (by norm_num)
  have g577 : 577 ∈ P :=
    S1 577 (by norm_num) (by norm_num) (hnz (by norm_num)) 1153 g1153 (by norm_num)
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 577 g577 (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have hD : n.factorization 2 % (2 * 2008) = 2008 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d2008 hP E (two_pow_add_one_dvd_of_odd_mul (d := 2008) hD)
