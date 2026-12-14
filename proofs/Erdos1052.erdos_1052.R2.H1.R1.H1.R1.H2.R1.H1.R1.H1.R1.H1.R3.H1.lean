import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R3
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R3.H1 states the same proposition as OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R3.H1,
-- solved in proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R3.H1.lean (LTS a6d343a). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R3.H1.lean (via LTS Wiki)

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R3
-- Credit: @muhuuh (uses sum_udiv_of_isUnitaryPerfect and sum_udiv_eq_prod from the ancestor reduction
-- Erdos1052.erdos_1052.R2)
-- For a simple odd prime p of n, 1 + p is a factor of ∏ (1 + q^e) = 2n. It is even, so (p+1)/2 | n, and it is
-- coprime to p, so 1 + p | 2p · (n/p) gives 1 + p | 2 · (n/p).

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R3.H1 := by
  intro n hn p hp
  rw [Finset.mem_filter] at hp
  obtain ⟨hpf, hp2, he⟩ := hp
  have hpp := Nat.prime_of_mem_primeFactors hpf
  have hpn := Nat.dvd_of_mem_primeFactors hpf
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hs
  have hd : 1 + p ∣ 2 * n := by
    rw [← hs]
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hpf
    rw [he, pow_one] at h
    exact h
  have hodd := hpp.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hodd
  have h3 : 3 ≤ p := by have := hpp.two_le; omega
  refine ⟨h3, ?_, ?_⟩
  · have e : 1 + p = 2 * ((p + 1) / 2) := by omega
    rw [e] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd
  · obtain ⟨m, hm⟩ := hpn
    have hnm : n / p = m := by rw [hm, Nat.mul_div_cancel_left _ hpp.pos]
    rw [hnm]
    rw [hm] at hd
    have hcop : Nat.Coprime (1 + p) p :=
      Nat.coprime_add_self_left.mpr (Nat.coprime_one_left p)
    have h' : 1 + p ∣ p * (2 * m) := by
      have e2 : 2 * (p * m) = p * (2 * m) := by ring
      rw [← e2]
      exact hd
    exact hcop.dvd_of_dvd_mul_left h'
