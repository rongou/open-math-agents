import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1:
-- 3 is the only repeated odd prime of the unitary perfect number n (here with exponent 11), and
-- a = padicValNat 2 n is an odd multiple of 472 (a mod 944 = 472).  This case is impossible, so any bound works.
-- The argument uses neither the exponent of 3 nor the other conditions on a.

namespace S17E1052L472

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- Section 1. Lucas certificates for the 23-digit prime factor P23 = 25342605037666235678081 of 2^472 + 1.
-- 2^472 + 1 = 257 * P23 * P118 (factorization from factordb.com; only the divisibility by P23 is used and it is
-- checked below by norm_num).  P23 - 1 = 2^7 * 5 * 59 * 41771 * 69439 * 231388057 and
-- 231388057 - 1 = 2^3 * 3^3 * 1071241 (computed for this file).  The certificate pattern is the one of the
-- theorems prime_<p> in reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean
-- (lucas_primality and reduce_mod_char).

theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem c2 : Nat.Prime 1071241 := L _ 7 [2, 2, 2, 3, 5, 79, 113]
@[simp] theorem c1 : Nat.Prime 231388057 := L _ 5 [2, 2, 2, 3, 3, 3, 1071241]
@[simp] theorem pr472_25342605037666235678081 : Nat.Prime 25342605037666235678081 := L _ 3 [2, 2, 2, 2, 2, 2, 2, 5, 59, 41771, 69439, 231388057]

theorem not_odd_mul_472 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    m % (2 * 472) ≠ 472 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro h
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 472) h
  have epow : (2 : ℕ) ^ 472 = 2 ^ 236 * 2 ^ 236 := by rw [← pow_add]
  rw [epow] at hd
  have qbig : 25342605037666235678081 ∣ 2 ^ 236 * 2 ^ 236 + 1 := ⟨481179036509768497015420550457208111785134994520324398393188410902867439380014463968159960257772718696016930349075972737, by norm_num⟩
  have gbig : 25342605037666235678081 ∈ P := S2 25342605037666235678081 pr472_25342605037666235678081 (by norm_num) (hnz (by norm_num)) (qbig.trans hd)
  have g673 : 673 ∈ P := S1 673 (by norm_num) (by norm_num) (hnz (by norm_num)) 25342605037666235678081 gbig (by norm_num)
  have g337 : 337 ∈ P := S1 337 (by norm_num) (by norm_num) (hnz (by norm_num)) 673 g673 (by norm_num)
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 337 g337 (by norm_num)

-- Section 3. From a unitary perfect number to the balance equation (as in the main theorems of the parent files).
theorem no_upn_472 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hc : padicValNat 2 n % 944 = 472) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h9 : 3 ^ 2 ∣ n := ((hiff 3).mpr rfl).2.2
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num)).trans h9
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have t1 := not_odd_mul_472 hP E
  rw [ha] at t1
  exact t1 hc

end S17E1052L472

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hiff _ _ _ _ _ _ _ hc _ _
  exact (S17E1052L472.no_upn_472 h hiff hc).elim
