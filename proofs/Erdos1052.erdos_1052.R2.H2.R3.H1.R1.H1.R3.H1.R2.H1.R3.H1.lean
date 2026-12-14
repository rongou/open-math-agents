import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R3
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R3.H1 states the same proposition as OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R3.H1,
-- solved in proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1.H2.R3.H1.lean (LTS a6d343a). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1.H2.R3.H1.lean (via LTS Wiki)

/-!
# Proof of `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1.H2.R3.H1`

Unitary perfect reconstruction from a valid squarefree completion `(c, a, S)`.
-/

private lemma odd_ne_zero {c : ℕ} (hc : Odd c) : c ≠ 0 := by
  rintro rfl
  exact Nat.not_odd_zero hc

private lemma prod_primes_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, p :=
  Finset.prod_pos fun p hp => (hS p hp).pos

private lemma prod_primes_factorization {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
  rw [Nat.factorization_prod (fun p hp => (hS p hp).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(hS p hp).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private lemma prod_primes_primeFactors {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, prod_primes_factorization hS]
  split_ifs with h <;> simp [h]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R3.H1 := by
  intro c a S hc ha hS hbal
  set b := 2 ^ a * c
  set s := ∏ p ∈ S, p
  have hc0 : c ≠ 0 := odd_ne_zero hc
  have hb0 : b ≠ 0 := mul_ne_zero (pow_ne_zero a two_ne_zero) hc0
  have hs0 : s ≠ 0 := (prod_primes_pos fun p hp => (hS p hp).1).ne'
  have hns0 : b * s ≠ 0 := mul_ne_zero hb0 hs0
  have hcop : Nat.Coprime b s := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact ((hS p hp).1.coprime_iff_not_dvd.mpr (hS p hp).2).symm
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hs_pf : s.primeFactors = S := prod_primes_primeFactors hSprime
  have hdisj : Disjoint b.primeFactors S := by
    rw [← hs_pf]
    exact hcop.disjoint_primeFactors
  have hfac_add : (b * s).factorization = b.factorization + s.factorization :=
    Nat.factorization_mul hb0 hs0
  have h2_not_mem : 2 ∉ S := by
    intro h2
    apply (hS 2 h2).2
    have h2_dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    exact dvd_mul_of_dvd_left h2_dvd c
  have hfac_2 : (b * s).factorization 2 = a := by
    rw [hfac_add, Finsupp.add_apply, prod_primes_factorization hSprime, if_neg h2_not_mem, add_zero]
    rw [Nat.factorization_mul (pow_ne_zero a two_ne_zero) hc0, Finsupp.add_apply]
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have h2ndvd : ¬ 2 ∣ c := fun h => hc.not_two_dvd_nat h
    rw [Nat.factorization_eq_zero_of_not_dvd h2ndvd, add_zero]
  have hfac_S : ∀ p ∈ S, (b * s).factorization p = 1 := by
    intro p hp
    rw [hfac_add, Finsupp.add_apply, prod_primes_factorization hSprime, if_pos hp]
    rw [Nat.factorization_eq_zero_of_not_dvd (hS p hp).2, zero_add]
  have hprod_eq : ∏ p ∈ (b * s).primeFactors, (1 + p ^ (b * s).factorization p) = 2 * (b * s) := by
    rw [Nat.primeFactors_mul hb0 hs0, hs_pf, Finset.prod_union hdisj]
    have h1 : ∏ p ∈ b.primeFactors, (1 + p ^ (b * s).factorization p) =
        ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpS : p ∉ S := Finset.disjoint_left.mp hdisj hp
      rw [hfac_add, Finsupp.add_apply, prod_primes_factorization hSprime, if_neg hpS, add_zero]
    have h2 : ∏ p ∈ S, (1 + p ^ (b * s).factorization p) = ∏ p ∈ S, (1 + p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hfac_S p hp, pow_one]
    rw [h1, h2, hbal, mul_assoc]
  have hsum : (∑ i ∈ Erdos1052.properUnitaryDivisors (b * s), i) + (b * s) = 2 * (b * s) := by
    rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_sum_proper_add hns0,
      OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hns0, hprod_eq]
  refine ⟨⟨?_, Nat.pos_of_ne_zero hns0⟩, hfac_2, hfac_S⟩
  omega
