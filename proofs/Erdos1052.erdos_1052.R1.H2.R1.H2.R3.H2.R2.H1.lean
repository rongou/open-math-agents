import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H1

Take the 2-adic valuation of `prod_eq_two_mul hn`. Since `4 ≤ a`, `1 + 2 ^ a` is odd and
contributes `0`, leaving the exact sum over `n.primeFactors.erase 2`.

Credit: @DPS0340
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2.H1 := by
  intro n hn ha4
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hge1 : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2).pow
      (n := n.factorization p)
    have h2dvd : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd
  have hsum : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul hn
  have hv2eq : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 = (2 * n).factorization 2 :=
    congrArg (fun m => m.factorization 2) hsum
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finset_sum_apply,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, haeq] at hv2eq
  rw [← Finset.add_sum_erase _ _ h2mem, haeq] at hv2eq
  have hodd2 : (1 + 2 ^ padicValNat 2 n).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2pow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    intro hdvd
    have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2pow).mp hdvd
    omega
  rw [hodd2, zero_add] at hv2eq
  exact ⟨by omega, hge1⟩
