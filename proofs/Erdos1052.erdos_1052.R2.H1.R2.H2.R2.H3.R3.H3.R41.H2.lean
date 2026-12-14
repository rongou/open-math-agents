-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R3.H3.R1.H3.R41.H2
-- Credit: @filandra (clone of merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R41.H2)

import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R3_H3_R41
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R41.H2: the smallest odd prime factor p of a unitary
-- perfect number n, when n.factorization p = 1, has p + 1 a power of 2.
-- Proof: the balance equation prod over p^e || n of (1 + p^e) = 2n gives p + 1 | 2n. An odd prime r
-- dividing p + 1 then divides n, so p <= r by minimality; r <= p + 1, r = p would give p | 1, and
-- r = p + 1 is impossible since p + 1 is even and r is odd. So 2 is the only prime factor of p + 1.
-- The lemmas mem_udiv through prod_eq_two_mul (the balance equation) are copied from weed1231's merged
-- proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H1.lean, which reproduces them from the merged
-- reduction Erdos1052.erdos_1052.R1 by adammcarter.

namespace OMA.Desk5UPMersenne

open Finset

-- Unitary divisor sum as a product (pattern of the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R2.H2.R1.H1, @dogaozden).
lemma od_ppe {n : ℕ} (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  Nat.prod_factorization_pow_eq_self hn

lemma od_g_pf (e : ℕ → ℕ) (T : Finset ℕ) : (∀ p ∈ T, p.Prime ∧ e p ≠ 0) →
    (∏ p ∈ T, p ^ e p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    intro hT
    have ⟨hap, he⟩ := hT a (mem_insert_self a T)
    rw [prod_insert ha, Nat.primeFactors_mul (pow_ne_zero _ hap.ne_zero)
      (prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hT p (mem_insert_of_mem hp)).1.ne_zero),
      Nat.primeFactors_pow _ he, hap.primeFactors, ih fun p hp => hT p (mem_insert_of_mem hp)]
    rfl

lemma od_usum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Erdos1052.properUnitaryDivisors n, d + n =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have hP : ∀ p ∈ n.primeFactors, p.Prime ∧ n.factorization p ≠ 0 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Finsupp.mem_support_iff.mp (by simpa using hp)⟩
  have hins : {d ∈ Icc 1 n | d ∣ n ∧ d.Coprime (n / d)} =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    rw [Erdos1052.properUnitaryDivisors, ← Ico_insert_right hn, filter_insert,
      if_pos ⟨dvd_rfl, by simp [Nat.div_self hn]⟩]
  rw [prod_one_add, add_comm, ← show ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d = _ from
    sum_insert (by simp [Erdos1052.properUnitaryDivisors]), ← hins]
  refine (sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro T hT
    simp only [mem_powerset] at hT ⊢
    have hsd := prod_sdiff (f := fun p => p ^ n.factorization p) hT
    rw [od_ppe hn.ne'] at hsd
    have hapos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
      prod_pos fun p hp => pow_pos (hP p (hT hp)).1.pos _
    have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := Dvd.intro_left _ hsd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hapos, Nat.le_of_dvd hn hdvd⟩, hdvd, ?_⟩
    rw [Nat.div_eq_of_eq_mul_left hapos hsd.symm]
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hq' := mem_sdiff.mp hq
    exact Nat.coprime_pow_primes _ _ (hP p (hT hp)).1 (hP q hq'.1).1 fun h => hq'.2 (h ▸ hp)
  · intro d hd
    simp only [mem_filter] at hd
    exact mem_powerset.mpr (Nat.primeFactors_mono hd.2.1 hn.ne')
  · intro T hT
    simp only [mem_powerset] at hT
    exact od_g_pf _ T fun p hp => hP p (hT hp)
  · intro d hd
    simp only [mem_filter, mem_Icc] at hd
    obtain ⟨⟨hd1, -⟩, hdn, hcop⟩ := hd
    conv_rhs => rw [← od_ppe (n := d) (by omega)]
    refine prod_congr rfl fun p hp => ?_
    conv_lhs => rw [← Nat.mul_div_cancel' hdn]
    rw [Nat.factorization_mul (by omega) (Nat.div_pos (Nat.le_of_dvd hn hdn) hd1).ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (n := n / d) fun h => ?_, add_zero]
    have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h
    rw [hcop.gcd_eq_one] at this
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.mp this)

-- Balance equation: for a unitary perfect n the product of (1 + p^e) over p^e || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← od_usum n h.2, h.1, two_mul]

-- p + 1 is a power of 2 when p is the smallest odd prime factor of n and p || n.
theorem two_pow_of_min {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hp2 : p ≠ 2) (hmin : ∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) (hfac : n.factorization p = 1) :
    ∃ c : ℕ, p + 1 = 2 ^ c := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := hn.2.ne'
  have hdvd : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rw [prod_eq_two_mul hn] at h
    simp only [hfac, pow_one] at h
    rwa [add_comm] at h
  have hodd : Odd p := hpp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have := hpp.two_le
    rcases hodd with ⟨k, hk⟩
    omega
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro r hr hrd
  by_contra hr2
  have hrodd : Odd r := hr.odd_of_ne_two hr2
  have hcop : Nat.Coprime r 2 := (Nat.coprime_primes hr Nat.prime_two).mpr hr2
  have hrn : r ∣ n := hcop.dvd_of_dvd_mul_left (dvd_trans hrd hdvd)
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩
  have hpr : p ≤ r := hmin r hrmem hr2
  obtain ⟨k, hk⟩ := hrd
  rcases hrodd with ⟨a, ha⟩
  rcases hodd with ⟨b, hb⟩
  rcases k with _ | _ | k
  · simp at hk
  · simp at hk
    omega
  · nlinarith

end OMA.Desk5UPMersenne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R3_H3_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  exact OMA.Desk5UPMersenne.two_pow_of_min hn hp hp2 hmin hfac
