import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R1

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R1.H2 := by
  intro m d h1 h2 h3
  show 1 < m ∧ ¬ m.Prime
  refine ⟨by omega, fun hp => ?_⟩
  rcases hp.eq_one_or_self_of_dvd d h3 with h | h <;> omega
