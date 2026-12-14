import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R3
import Mathlib

/-!
# Divisibility for odd primes of exponent one in unitary perfect numbers

The unitary-divisor product formula, as used in
`Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H2.R3.H2`,
gives the factor `1 + p` in `2 * n`.
-/

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H2_R3.H1 := by
  intro n hn p hp
  obtain ⟨hmem, hp2, hexp⟩ := Finset.mem_filter.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hpdvd := Nat.dvd_of_mem_primeFactors hmem
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hfactor := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hmem
  rw [hexp, pow_one, hsum] at hfactor
  have hdouble : 2 * ((p + 1) / 2) = 1 + p := by
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
    omega
  have hhalf : (p + 1) / 2 ∣ n := by
    apply (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    rwa [hdouble]
  have hcop : (1 + p).Coprime p := Nat.coprime_add_self_left.mpr (Nat.coprime_one_left p)
  have hquot : 1 + p ∣ 2 * (n / p) := by
    apply hcop.dvd_of_dvd_mul_right
    rwa [mul_assoc, Nat.mul_comm (n / p) p, Nat.mul_div_cancel' hpdvd]
  exact ⟨by have := hprime.two_le; omega, hhalf, hquot⟩
