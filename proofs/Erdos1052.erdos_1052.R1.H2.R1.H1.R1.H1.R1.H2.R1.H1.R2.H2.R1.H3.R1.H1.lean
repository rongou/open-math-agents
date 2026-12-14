import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R1
-- Credit: @ReSparkOS
-- The class a = 128 mod 256 is empty, so A = 0 works.
-- a is an odd multiple of 128, so the Fermat number 2^128 + 1 divides 2^a + 1, and its prime factor
-- q = 5704689200685129054721 is a simple prime of n. From 3^11 + 1 = 4 * 67 * 661 the primes
-- 661 -> 331 -> 83 are simple as well. But 7 divides both q + 1 and 83 + 1, and an odd prime other
-- than 3 occurs only once on the left of the balance equation.
-- The lemma k_d128 and the three Lucas certificates below are taken from the merged sibling reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1 (by @adammcarter), which is not in the import
-- chain of this step; the route through that file was pointed out in notes #218504 (ayutaz) and
-- #253232 (Rexarrior).

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

theorem L (p a : ℕ) (l : List ℕ) (h : p - 1 = l.prod ∧ (∀ x ∈ l, x.Prime) ∧ (a : ZMod p) ^ (p - 1) = 1 ∧ ∀ x ∈ l, (a : ZMod p) ^ ((p - 1) / x) ≠ 1 := by simp; norm_num; reduce_mod_char; decide) : p.Prime :=
  lucas_primality p a h.2.2.1 fun q hq hd => by
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 (h.1 ▸ hd)
    exact (Nat.prime_dvd_prime_iff_eq hq (h.2.1 x hx)).1 hqx ▸ h.2.2.2 x hx

@[simp] theorem c3 : Nat.Prime 6939437 := L _ 2 [2, 2, 7, 139, 1783]
@[simp] theorem c2 : Nat.Prime 55515497 := L _ 3 [2, 2, 2, 6939437]
@[simp] theorem c1 : Nat.Prime 733803839347 := L _ 2 [2, 3, 2203, 55515497]
@[simp] theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := L _ 21 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 12497, 733803839347]

/-- `a` is not an odd multiple of `128` when `3 ^ 11` is the only repeated odd prime power. -/
theorem k_d128 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hd : 2 ^ 128 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, -, S7, -⟩ := facts hP hK E
  have g5704689200685129054721 : 5704689200685129054721 ∈ P :=
    S2 5704689200685129054721 prime_5704689200685129054721 (by norm_num) (hnz (by norm_num))
      ((by norm_num : 5704689200685129054721 ∣ 2 ^ 128 + 1).trans hd)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5704689200685129054721
    g5704689200685129054721 83 g83 (by norm_num) (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1.H1 := by
  refine ⟨0, fun n h hiff he _ _ _ _ _ _ _ h256 => ?_⟩
  exfalso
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
  have h256' : n.factorization 2 % (2 * 128) = 128 := by
    rw [ha]
    exact h256
  exact OMA.Helpers.k_d128 hP E (two_pow_add_one_dvd_of_odd_mul (d := 128) h256')
