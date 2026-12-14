import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3.R1.H3.R2.H2
-- Credit: @mjsechrest2

open scoped BigOperators

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1_H3_R2.H2 := by
  intro n _ q hq hdvd
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hprod_ne : (∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p)) ≠ 0 :=
    (Finset.prod_pos fun p _ => by positivity).ne'
  have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hq_prime.ne_zero) hprod_ne).mpr hdvd q
  rw [Nat.Prime.factorization_pow hq_prime, Finsupp.single_eq_same,
    Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply] at hle
  exact hle
