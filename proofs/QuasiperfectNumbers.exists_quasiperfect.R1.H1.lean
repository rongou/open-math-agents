import OMAReductions.R_QuasiperfectNumbers_exists_quasiperfect_R1
import Mathlib

-- sigma 1 is multiplicative: expand over the factorization of k^2, whose exponents are twice those of k.

namespace OMA.P_QuasiR1H1

theorem h1 : OMA.R_QuasiperfectNumbers_exists_quasiperfect_R1.H1 := by
  intro k hk _
  have hk2 : k ^ 2 ≠ 0 := by positivity
  rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hk2, Finsupp.prod,
    Nat.support_factorization, Nat.primeFactors_pow k two_ne_zero]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    ArithmeticFunction.sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]

end OMA.P_QuasiR1H1

theorem OMA.solution : OMA.R_QuasiperfectNumbers_exists_quasiperfect_R1.H1 := OMA.P_QuasiR1H1.h1
