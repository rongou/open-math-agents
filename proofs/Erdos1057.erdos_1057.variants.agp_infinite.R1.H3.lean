import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1

-- Credit: @FransDevelopment
-- Shorter proof of Korselt sufficiency. The first solution remains credited to ivillar.
-- Apply Euler's congruence directly at each prime, then recombine by squarefreeness.
theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1.H3 := by
  intro n hn hcomp hs hd b _ hc
  refine ⟨?_, hcomp, hn⟩
  change n ∣ b ^ (n - 1) - 1
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hs]
  refine Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
  intro p hp
  obtain ⟨h, d, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨k, hk⟩ := hd p h d
  have e := (Nat.ModEq.pow_totient (hc.of_dvd_left d).symm).pow k
  rw [Nat.totient_prime h, ← pow_mul, ← hk, one_pow] at e
  exact e.symm.dvd'
