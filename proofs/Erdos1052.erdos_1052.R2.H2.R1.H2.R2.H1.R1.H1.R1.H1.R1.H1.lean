import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1
(core-coupled primitive Fermat-root primes are bounded by the prime-power core c).
-/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro c hcodd _hc2 hc1 _hc9 hc25
  refine ⟨c, ?_⟩
  intro a S
  dsimp only
  set b := 2 ^ a * c
  set u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
  intro _ha _hS4 _hSsub hSprime hbal _hcard
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hc1
  have hq_mem : q ∈ c.primeFactors := by rw [hq_eq]; exact Finset.mem_singleton_self q
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_c : q ∣ c := Nat.dvd_of_mem_primeFactors hq_mem
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ c := hq_dvd_c
    obtain ⟨m, hm⟩ := hcodd
    omega
  set F := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
    2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p ∧ ¬ Nat.Coprime (p + 1) c)
  have hq_dvd_each : ∀ p ∈ F, q ∣ 1 + p := by
    intro p hp
    have hnotcop : ¬ Nat.Coprime (p + 1) c := (Finset.mem_filter.mp hp).2.2.2.2.2
    have hgcd_gt1 : 1 < Nat.gcd (p + 1) c := by
      unfold Nat.Coprime at hnotcop
      have hpos : 0 < Nat.gcd (p + 1) c := Nat.gcd_pos_of_pos_left c (Nat.succ_pos p)
      omega
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (p + 1) c ≠ 1)
    have hr_c : r ∣ c := hr_dvd.trans (Nat.gcd_dvd_right _ _)
    have hr_p1 : r ∣ p + 1 := hr_dvd.trans (Nat.gcd_dvd_left _ _)
    have hr_mem : r ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_c, by omega⟩
    rw [hq_eq, Finset.mem_singleton] at hr_mem
    subst hr_mem
    rwa [add_comm]
  have hqpow_dvd_F : q ^ F.card ∣ ∏ p ∈ F, (1 + p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hq_dvd_each
  have hF_dvd_S : ∏ p ∈ F, (1 + p) ∣ ∏ p ∈ S, (1 + p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ S)
  have hqpow_dvd_rhs : q ^ F.card ∣ (2 * b) * ∏ p ∈ S, p := by
    rw [← hbal]
    exact (hqpow_dvd_F.trans hF_dvd_S).trans (dvd_mul_left _ u)
  have hcop_S : Nat.Coprime (q ^ F.card) (∏ p ∈ S, p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro p hpS
    have hp_prime : p.Prime := (hSprime p hpS).1
    have hp_ndvd_b : ¬ p ∣ b := (hSprime p hpS).2
    have hqp : q ≠ p := by
      rintro rfl
      exact hp_ndvd_b (hq_dvd_c.trans (dvd_mul_left c (2 ^ a)))
    exact (Nat.coprime_primes hq_prime hp_prime).mpr hqp
  have hqpow_dvd_2b : q ^ F.card ∣ 2 * b := (hcop_S.dvd_mul_right).mp hqpow_dvd_rhs
  have h2b_eq : 2 * b = 2 ^ (a + 1) * c := by
    dsimp only [b]; ring
  rw [h2b_eq] at hqpow_dvd_2b
  have hcop_2 : Nat.Coprime (q ^ F.card) (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hq_prime Nat.prime_two).mpr hq_ne2).pow _ _
  have hqpow_dvd_c : q ^ F.card ∣ c := (hcop_2.dvd_mul_left).mp hqpow_dvd_2b
  have hqpow_le : q ^ F.card ≤ c := Nat.le_of_dvd (by omega) hqpow_dvd_c
  have h2_le_q : 2 ^ F.card ≤ q ^ F.card := Nat.pow_le_pow_left hq_prime.two_le F.card
  have hlt : F.card < 2 ^ F.card := Nat.lt_two_pow_self
  omega
