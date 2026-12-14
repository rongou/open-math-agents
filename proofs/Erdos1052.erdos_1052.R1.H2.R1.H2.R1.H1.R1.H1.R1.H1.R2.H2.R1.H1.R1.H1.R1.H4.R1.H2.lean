import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

/-! Unique supplier for a unitary perfect number. If an odd prime `r` with `e_r ≤ 1` divided
both `1 + b ^ e_b` and `1 + c ^ e_c` for two different prime factors `b` and `c`, then
`r ^ 2` would divide `∏ (1 + p ^ e_p) = 2 n` (the unitary divisor sum, engine
`OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul` on the parent chain), hence `n`, so `2 ≤ e_r`.
Same statement as H1 of #69094; this is our accepted PR 70243 (desk-4) under the #69225 import. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro n r hn hr hr2 hrn b hb c hc hbc hdb hdc
  have prod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have n0 : n ≠ 0 := hn.2.ne'
  have sub : ({b, c} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    · rw [Finset.mem_singleton.mp hx]
      exact hc
  have d1 : ∏ p ∈ ({b, c} : Finset ℕ), (1 + p ^ n.factorization p) ∣ 2 * n :=
    prod ▸ Finset.prod_dvd_prod_of_subset _ _ _ sub
  rw [Finset.prod_pair hbc] at d1
  have d2 : r ^ 2 ∣ 2 * n := by
    have h : r * r ∣ (1 + b ^ n.factorization b) * (1 + c ^ n.factorization c) :=
      mul_dvd_mul hdb hdc
    exact (pow_two r ▸ h).trans d1
  have cop : Nat.Coprime (r ^ 2) 2 :=
    Nat.Coprime.pow_left 2 ((Nat.coprime_primes hr Nat.prime_two).mpr hr2)
  have d3 : r ^ 2 ∣ n := cop.dvd_of_dvd_mul_left d2
  have h2 := (hr.pow_dvd_iff_le_factorization n0).mp d3
  omega
