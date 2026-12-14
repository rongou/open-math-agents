import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H3.R1.H4: hypothesis H4 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R2.H4.R3.H3.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 1256, so 2^1256 + 1 divides 2^a + 1.
-- Forced simple primes of n: 311 <- 8238389 <- 4914060388472339641563884985215767969679703073 (prime factor of 2^1256 + 1); 883 <- 8238389 <- 4914060388472339641563884985215767969679703073 (prime factor of 2^1256 + 1).
-- Contradiction: 13 divides both 311 + 1 and 883 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem c2 : Nat.Prime 38632621 := L _ 6 [2, 2, 3, 5, 13, 49529]
@[simp] theorem c3 : Nat.Prime 7237457 := L _ 3 [2, 2, 2, 2, 23, 71, 277]
@[simp] theorem c1 : Nat.Prime 3008137661922881535269 := L _ 2 [2, 2, 13, 206897, 7237457, 38632621]
@[simp] theorem c5 : Nat.Prime 104927549 := L _ 2 [2, 2, 11, 349, 6833]
@[simp] theorem c6 : Nat.Prime 1956358519 := L _ 3 [2, 3, 23, 1753, 8087]
@[simp] theorem c4 : Nat.Prime 9853243409469116689 := L _ 13 [2, 2, 2, 2, 3, 104927549, 1956358519]
@[simp] theorem prime_4914060388472339641563884985215767969679703073 : Nat.Prime 4914060388472339641563884985215767969679703073 := L _ 13 [2, 2, 2, 2, 2, 3, 11, 157, 9853243409469116689, 3008137661922881535269]

/-- `a` is not an odd multiple of `1256` when a power of `3` is the only repeated odd prime power. -/
theorem k_d1256 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 1256 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 1256 = (2 ^ 200) ^ 6 * 2 ^ 56 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 6 * 2 ^ 56 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4914060388472339641563884985215767969679703073 : 4914060388472339641563884985215767969679703073 ∈ P :=
    S2 4914060388472339641563884985215767969679703073 prime_4914060388472339641563884985215767969679703073 (by norm_num) (hnz (by norm_num)) (R 4914060388472339641563884985215767969679703073 (by norm_num))
  have g8238389 : 8238389 ∈ P :=
    S1 8238389 (by norm_num) (by norm_num) (hnz (by norm_num)) 4914060388472339641563884985215767969679703073 g4914060388472339641563884985215767969679703073 (by norm_num)
  have g311 : 311 ∈ P :=
    S1 311 (by norm_num) (by norm_num) (hnz (by norm_num)) 8238389 g8238389 (by norm_num)
  have g883 : 883 ∈ P :=
    S1 883 (by norm_num) (by norm_num) (hnz (by norm_num)) 8238389 g8238389 (by norm_num)
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 311 g311 883 g883 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3_H3_R1.H4 := by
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
  have hD : n.factorization 2 % (2 * 1256) = 1256 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d1256 hP E (two_pow_add_one_dvd_of_odd_mul (d := 1256) hD)
