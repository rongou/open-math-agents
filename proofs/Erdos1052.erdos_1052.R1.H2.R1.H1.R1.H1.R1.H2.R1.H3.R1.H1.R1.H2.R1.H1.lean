import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H2.R1.H1:
-- 3 is the only repeated odd prime of the unitary perfect number n, its exponent is 19, and
-- a = padicValNat 2 n is an odd multiple of 269 (a mod 538 = 269).  This case is impossible, so any bound works.

namespace S7E1052L269

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main

-- Section 1. Lucas certificates for the 24-digit prime factor P24 of 2^269 + 1.
-- 2^269 + 1 = 3 * P24 * P57 (factorization from factordb.com; only the divisibility by P24 is used and it is
-- checked below by norm_num).  The certificate pattern is the one of the theorems prime_<p> in
-- reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean (lucas_primality and reduce_mod_char);
-- the prime factorizations of p - 1 were computed for this file.

theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem c1 : Nat.Prime 32873221 := L _ 6 [2, 2, 3, 3, 5, 181, 1009]
@[simp] theorem c3 : Nat.Prime 4220269 := L _ 14 [2, 2, 3, 13, 13, 2081]
@[simp] theorem c2 : Nat.Prime 369054083513 := L _ 3 [2, 2, 2, 17, 643, 4220269]
@[simp] theorem pr269_424255915796187428893811 : Nat.Prime 424255915796187428893811 := L _ 7 [2, 5, 13, 269, 32873221, 369054083513]

theorem not_odd_mul_269 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p) :
    m % (2 * 269) ≠ 269 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro h
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 269) h
  have epow : (2 : ℕ) ^ 269 = 2 ^ 134 * 2 ^ 135 := by rw [← pow_add]
  rw [epow] at hd
  have qbig0 : 424255915796187428893811 ∣ 2 ^ 134 * 2 ^ 135 + 1 := ⟨2235841056575359074628191215124987594855173497154896695483, by norm_num⟩
  have gbig0 : 424255915796187428893811 ∈ P := S2 424255915796187428893811 pr269_424255915796187428893811 (by norm_num) (hnz (by norm_num)) (qbig0.trans hd)
  have g13513 : 13513 ∈ P := S1 13513 (by norm_num) (by norm_num) (hnz (by norm_num)) 424255915796187428893811 gbig0 (by norm_num)
  exact absurd (S3 233 (by norm_num) (by norm_num) (hnz (by norm_num)) 424255915796187428893811 gbig0 13513 g13513 (by norm_num) (by norm_num)) (by norm_num)

-- Section 3. From a unitary perfect number to the balance equation (as in the main theorems of the parent files).
theorem no_upn_269 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 19)
    (hc : padicValNat 2 n % 538 = 269) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have t1 := not_odd_mul_269 hP E
  rw [ha] at t1
  exact t1 hc

end S7E1052L269

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff he _ _ _ _ _ hc _ => ?_⟩
  exact (S7E1052L269.no_upn_269 h hiff he hc).elim
