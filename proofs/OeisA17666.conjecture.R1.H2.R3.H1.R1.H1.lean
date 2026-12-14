import OMAReductions.R_OeisA17666_conjecture_R1_H2_R3_H1_R1
import Mathlib

-- Step OeisA17666.conjecture.R1.H2.R3.H1.R1.H1: hypothesis H1 of reduction OeisA17666.conjecture.R1.H2.R3.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OeisA17666 ArithmeticFunction
open scoped ArithmeticFunction.sigma
open ArithmeticFunction


theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H2_R3_H1_R1.H1 := by
  unfold OMA.R_OeisA17666_conjecture_R1_H2_R3_H1_R1.H1
  intro b hb hs
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact (Nat.not_odd_zero) hb
  have hcard : Odd b.divisors.card := by
    rw [ArithmeticFunction.sigma_one_apply, Finset.odd_sum_iff_odd_card_odd] at hs
    have hf : b.divisors.filter (fun x => Odd x) = b.divisors :=
      Finset.filter_true_of_mem (fun d hd => Odd.of_dvd_nat hb (Nat.dvd_of_mem_divisors hd))
    rwa [hf] at hs
  rw [Nat.card_divisors hb0] at hcard
  have hev : ∀ p ∈ b.primeFactors, Even (b.factorization p) := by
    intro p hp
    by_contra h
    rw [Nat.not_even_iff_odd] at h
    have h2 : 2 ∣ b.factorization p + 1 := even_iff_two_dvd.mp h.add_one
    have h3 := dvd_trans h2 (Finset.dvd_prod_of_mem (fun q => b.factorization q + 1) hp)
    exact (Nat.not_even_iff_odd.mpr hcard) (even_iff_two_dvd.mpr h3)
  refine ⟨∏ p ∈ b.primeFactors, p ^ (b.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hb0]
  rw [Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_add]
  congr 1
  obtain ⟨k, hk⟩ := hev p hp
  omega
