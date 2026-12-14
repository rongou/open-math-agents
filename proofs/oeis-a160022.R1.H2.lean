import OMAReductions.R_oeis_a160022_R1

open Polynomial

theorem OMA.solution : OMA.R_oeis_a160022_R1.H2 := by
  unfold OMA.R_oeis_a160022_R1.H2
  have hm : (X ^ 4 + C (706 : ℤ) : ℤ[X]).Monic := monic_X_pow_add_C 706 (by norm_num)
  have hd : (X ^ 4 + C (706 : ℤ) : ℤ[X]).natDegree = 4 := natDegree_X_pow_add_C
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  refine Polynomial.IsEisensteinAt.irreducible
    (hm.isEisensteinAt_of_mem_of_notMem hP.ne_top ?_ ?_) hP hm.isPrimitive (by rw [hd]; norm_num)
  · intro n hn
    rw [hd] at hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [coeff_X_pow, coeff_C]
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num [coeff_X_pow, coeff_C]
