import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R1.H2

1. `1 + 2 ^ a` is odd and divides `2 * n`, forcing `2 ^ a + 1 ∣ n / 2 ^ a`.
2. Coprimality of `q ^ e_q` with `1 + q ^ e_q` yields cross-divisibility for every `q ∈ S`.

Credit: @DPS0340
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro n hn ha4 S _
  dsimp only
  set P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  intro hbal
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hdvd2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, add_comm, ← haeq]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h2pow : 2 ^ padicValNat 2 n ∣ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact pow_padicValNat_dvd
  have h2mul : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow]
  rw [h2mul] at hdvd2n
  have hcop2 : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) := by
    apply Nat.Coprime.pow_right
    have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    rw [Nat.coprime_two_right, Nat.odd_iff]
    obtain ⟨k, hk⟩ := h2p
    omega
  refine ⟨hcop2.dvd_of_dvd_mul_left hdvd2n, fun q hq => ?_⟩
  have hqdvd : q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)) := by
    rw [hbal]
    exact ((Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hq).mul_left _).mul_right _
  rw [← Finset.mul_prod_erase S (fun r => 1 + r ^ n.factorization r) hq] at hqdvd
  have hrearr : (1 + 2 ^ padicValNat 2 n) *
      ((1 + q ^ n.factorization q) * ∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p)) =
      (1 + q ^ n.factorization q) *
      ((1 + 2 ^ padicValNat 2 n) * (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ P, (1 + p))) := by
    ring
  rw [hrearr] at hqdvd
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
    simpa [add_comm] using Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q ^ n.factorization q))
  exact hcop.dvd_of_dvd_mul_left hqdvd
