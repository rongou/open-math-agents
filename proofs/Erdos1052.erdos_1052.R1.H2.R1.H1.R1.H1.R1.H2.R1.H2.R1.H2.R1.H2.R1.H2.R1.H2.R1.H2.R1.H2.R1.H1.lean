import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- (b-ionut-r): 3 is the only repeated odd prime of the unitary perfect number n, v3(n) = 13, and a = padicValNat 2 n mod 1168 = 584.
-- The class is empty, so A = 0 works: a is an odd multiple of 584, so 2^584 + 1 divides 2^a + 1.
-- Forced simple primes of n: 32871186029052837857 (prime factor of 2^584 + 1); 126923 <- 32871186029052837857.
-- Contradiction: 7 divides both 32871186029052837857 + 1 and 126923 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation. Only the hypotheses on n, the repeated-prime condition and
-- a mod 1168 = 584 are used.
--
-- The block below (the Pratt certificate for 32871186029052837857 and the lemma k_d584) is copied unchanged, apart from
-- the namespace, from the merged proof proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.lean
-- (credited there to ReSparkOS). It uses the shared lemmas of the ancestor reductions R1.H2.R1.H1.R1 and
-- R1.H2.R1.H1.R1.H1.R1, which are in this file's import chain. The wrapper follows the one written by the desk-4 lane
-- of our fleet for the v3(n) = 11 sibling (H1 of reduction ...R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1).

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.E1052D5R54
theorem lcert {p : ℕ} (a : ZMod p) (L : List ℕ) (h : p - 1 = L.prod) (h1 : a ^ (p - 1) = 1)
    (hL : ∀ q ∈ L, q.Prime) (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

theorem prime_32871186029052837857 : Nat.Prime 32871186029052837857 :=
  lcert 3 [2, 2, 2, 2, 2, 13, 73, 163, 209333, 31722973] (by norm_num) (by reduce_mod_char) (by norm_num) (by simp; reduce_mod_char; decide)

/-- `a` is not an odd multiple of `584` when a power of `3` is the only repeated odd prime power. -/
theorem k_d584 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 584 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 584 = (2 ^ 200) ^ 2 * 2 ^ 184 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 184 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g32871186029052837857 : 32871186029052837857 ∈ P :=
    S2 32871186029052837857 prime_32871186029052837857 (by norm_num) (hnz (by norm_num)) (R 32871186029052837857 (by norm_num))
  have g126923 : 126923 ∈ P :=
    S1 126923 (by norm_num) (by norm_num) (hnz (by norm_num)) 32871186029052837857 g32871186029052837857 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 32871186029052837857 g32871186029052837857 126923 g126923 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.E1052D5R54

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff _h3 _h16 _h262 _hd hcls _hk _h1136 _h976 _h944 _h48 _h848 => ?_⟩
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
  have hD : n.factorization 2 % (2 * 584) = 584 := by
    rw [ha]
    exact hcls
  exact OMA.E1052D5R54.k_d584 hP E (two_pow_add_one_dvd_of_odd_mul (d := 584) hD)
