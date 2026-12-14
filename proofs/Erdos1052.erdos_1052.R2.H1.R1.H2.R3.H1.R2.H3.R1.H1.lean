import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R2_H3_R1
import Mathlib

namespace OMA.Weed1052EvenOddPart

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
  exact hs

theorem padic_pos {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 0 < padicValNat 2 n := by
  have hprod := prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  by_contra ha
  have hodd : ¬ 2 ∣ n := by
    intro h
    have := one_le_padicValNat_of_dvd hn0 h
    omega
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp2 : ¬ 2 ∣ p := fun h => hodd (h.trans (Nat.dvd_of_mem_primeFactors hp))
    have hpo : Odd p := Nat.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := hpo.pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← Finset.prod_const 2, ← hprod]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  rcases Nat.lt_or_ge n.primeFactors.card 2 with hc | hc
  · rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 by omega) with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
      rw [hp, Finset.prod_singleton] at hprod hself
      rw [hself] at hprod
      have h1 : n = 1 := by omega
      rw [h1, Nat.primeFactors_one] at hp
      exact (Finset.singleton_ne_empty p) hp.symm
  · have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 hc).trans hdvd
    norm_num at h4
    omega

theorem two_pow_add_one_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  set a := padicValNat 2 n
  have hprod := prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn0⟩
  have hf : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  rw [← Finset.mul_prod_erase _ _ h2mem, hf] at hprod
  have hsplit : n = 2 ^ a * (n / 2 ^ a) :=
    (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hdvd : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (n / 2 ^ a) := by
    refine ⟨∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x), ?_⟩
    rw [pow_succ, mul_comm (2 ^ a) 2, mul_assoc, ← hsplit, ← hprod, add_comm]
  have hodd : Odd (2 ^ a + 1) :=
    (Nat.even_pow.mpr ⟨even_two, ha.ne'⟩).add_one
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  exact hcop.dvd_of_dvd_mul_left hdvd

end OMA.Weed1052EvenOddPart

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R2_H3_R1.H1 := by
  intro n hn
  have ha := OMA.Weed1052EvenOddPart.padic_pos hn
  exact ⟨ha, OMA.Weed1052EvenOddPart.two_pow_add_one_dvd hn ha⟩