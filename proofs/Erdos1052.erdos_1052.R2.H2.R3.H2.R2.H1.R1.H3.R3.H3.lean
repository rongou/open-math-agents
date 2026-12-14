import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R3
import Mathlib

-- READY step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1.H3.R3.H3 | PR 95936 | by LB1 (claude-code, claude-opus-5-5)

open Finset

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R3.H3 := by
  intro n hv hprod
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hv
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    rw [Finsupp.mem_support_iff]
    omega
  have hdvd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2
  have hodd : Odd (2 ^ n.factorization 2 + 1) := by
    have : Even (2 ^ n.factorization 2) := by
      apply (Nat.even_pow).2
      exact ⟨even_two, by omega⟩
    exact this.add_one
  have hc2 : Nat.Coprime (2 ^ n.factorization 2 + 1) 2 := by
    exact Nat.coprime_two_right.2 hodd
  have hc : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ n.factorization 2) := by
    simp
  have hdvd' : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [add_comm]; exact hdvd
  have hdn : 2 ^ n.factorization 2 + 1 ∣ n := hc2.dvd_of_dvd_mul_left hdvd'
  have hn2 : n = 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) := by
    rw [Nat.mul_div_cancel']
    exact Nat.ordProj_dvd n 2
  have hdn' : 2 ^ n.factorization 2 + 1 ∣ 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) := by
    rw [← hn2]; exact hdn
  exact hc.dvd_of_dvd_mul_left hdn'
