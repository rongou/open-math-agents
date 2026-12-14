import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H2_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H3.R1.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H3.R1.H2.R2.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H3.R1.H3.R1, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1052.erdos_1052.R2.H1.R2.H1.R4.H3.R1.H3.R1.H2.lean

-- Step Erdos1052.erdos_1052.R2.H1.R4.H2.R2.H1.R1.H2
-- Credit: @bgross0; valuation counting argument adapted from @dogaozden's
-- accepted Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R1.H2.R1.H3 proof.

open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H3_R1_H2_R2_H1_R1.H2 := by
  intro n hperfect
  have hn0 : 0 < n := hperfect.2
  have hid : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n :=
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hperfect).2
  have hn : n ≠ 0 := hn0.ne'
  have hne : ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p) ≠ 0 := fun p _ => by positivity
  have key : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2
      = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have rhs : (2 * n).factorization 2 = 1 + n.factorization 2 := by
    rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
  have one_le : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hp2 := Finset.ne_of_mem_erase hp
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    obtain ⟨k, hk⟩ := hodd
    exact Nat.prime_two.factorization_pos_of_dvd (by positivity) ⟨k + 1, by omega⟩
  have lower : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum one_le
  have sub : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  rw [← key, hid, rhs] at sub
  have hc : n.primeFactors.card ≤ (n.primeFactors.erase 2).card + 1 := by
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [Finset.card_erase_of_mem h2]
      have := Finset.card_pos.mpr ⟨2, h2⟩
      omega
    · rw [Finset.erase_eq_of_notMem h2]
      omega
  omega
