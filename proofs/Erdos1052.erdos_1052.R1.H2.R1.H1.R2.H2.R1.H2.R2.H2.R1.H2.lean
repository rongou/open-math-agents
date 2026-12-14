import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R2.H2.R1.H2: each odd prime power p^e exactly dividing n makes 1 + p^e even, so 2^(number of odd primes) divides the product 2n of the balance equation; compare 2-adic valuations
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R2_H2_R1.H2 := by
  show ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ padicValNat 2 n + 2
  intro n h
  have hn : n ≠ 0 := Nat.pos_iff_ne_zero.mp h.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h
  have hdvd1 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have hdvd2 : ∏ _p ∈ n.primeFactors.erase 2, 2 ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp'.2
    have hodd : Odd p := hpp.odd_of_ne_two hp'.1
    have hev : Even (1 + p ^ n.factorization p) := odd_one.add_odd hodd.pow
    exact even_iff_two_dvd.mp hev
  rw [Finset.prod_const] at hdvd2
  have h2 := hdvd2.trans hdvd1
  rw [hprod] at h2
  have h2n : 2 * n ≠ 0 := by omega
  have hle : (n.primeFactors.erase 2).card ≤ padicValNat 2 (2 * n) :=
    (padicValNat_dvd_iff_le h2n).mp h2
  have e2 : padicValNat 2 2 = 1 := by simp
  rw [padicValNat.mul (by norm_num) hn, e2] at hle
  have hc : n.primeFactors.card - 1 ≤ (n.primeFactors.erase 2).card := Finset.pred_card_le_card_erase
  omega
