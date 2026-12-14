import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H3.R1.H1

Deduce `3 ≤ a` from `4 ≤ S.card ≤ a + 1`, cancel `2 ^ (a + 1)` from `2 ^ a + 1 ∣ 2 * n`, and
bound `9 ≤ 2 ^ a + 1`.

Credit: @DPS0340
-/

namespace ProofR2H1R2H1R3H3R1H1

private lemma prod_eq_2n {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  exact hsum

private lemma odd_count_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤
      n.factorization 2 + 1 := by
  have hpos : 0 < n := hn.2
  have hsum := prod_eq_2n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let O := n.primeFactors.erase 2
  have hO_eq : O = S ∪ R := by
    ext p
    simp only [O, S, R, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S R := Finset.disjoint_left.mpr fun p hpS hpR =>
    (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hcard : S.card + R.card = O.card := by
    rw [hO_eq, Finset.card_union_of_disjoint hdisj]
  have htwo_dvd_O : 2 ^ O.card ∣ ∏ p ∈ O, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hpO => by
      obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpO
      have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
      exact (odd_one.add_odd hodd.pow).two_dvd
  have hO_dvd_all : (∏ p ∈ O, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.prod_dvd_prod_of_subset O n.primeFactors _ (Finset.erase_subset 2 _)
  have hpow_dvd : 2 ^ O.card ∣ 2 * n := htwo_dvd_O.trans hO_dvd_all
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (by decide))
    (mul_ne_zero (by decide) hpos.ne')).mpr hpow_dvd 2
  rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_mul (by decide) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hle
  change S.card + R.card ≤ n.factorization 2 + 1
  omega

theorem h1 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R1.H1 := by
  intro n hn h4
  have hcnt := odd_count_le hn
  have ha3 : 3 ≤ n.factorization 2 := by omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hdvd2n : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← prod_eq_2n hn, add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h2pow : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have h2mul : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow]
  rw [h2mul] at hdvd2n
  have hcop2 : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) := by
    apply Nat.Coprime.pow_right
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    rw [Nat.coprime_two_right, Nat.odd_iff]
    obtain ⟨k, hk⟩ := h2p
    omega
  have h9 : 9 ≤ 2 ^ n.factorization 2 + 1 := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha3
    norm_num at this
    omega
  exact ⟨ha3, hcop2.dvd_of_dvd_mul_left hdvd2n, h9⟩

end ProofR2H1R2H1R3H3R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3_H3_R1.H1 :=
  ProofR2H1R2H1R3H3R1H1.h1
