import OMAReductions.R_Erdos936_erdos_936_variants_factorial_sub_one_R1

/-!
The squares of distinct prime divisors are pairwise coprime. Since each
square divides a powerful number, their product divides it as well.
Credits to NoahPuckett-IO and thatoneguy006 for the earlier proofs.
-/

open Nat in
theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_sub_one_R1.H1 := by
  intro c _ h
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_of_isRelPrime ?_ h
  intro p hp q hq hn
  exact coprime_iff_isRelPrime.mp
    (coprime_pow_primes _ _ (prime_of_mem_primeFactors hp) (prime_of_mem_primeFactors hq) hn)
