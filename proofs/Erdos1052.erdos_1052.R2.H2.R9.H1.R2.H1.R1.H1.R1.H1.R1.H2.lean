import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro c a U S primes eqn p hp r hr odd
  have prime := Nat.prime_of_mem_primeFactors hr
  have shift := Nat.dvd_of_mem_primeFactors hr
  have prod := shift.trans (Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q) hp)
  have rhs := prod.trans (dvd_mul_left _ U)
  rw [eqn] at rhs
  have ntwo : ¬ r ∣ 2 := by
    intro h
    rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
    · exact prime.ne_one h
    · obtain ⟨k, hk⟩ := odd
      omega
  rcases prime.dvd_mul.mp rhs with core | factors
  · have h := (prime.dvd_mul.mp core).resolve_left ntwo
    exact Or.inl ((prime.dvd_mul.mp h).resolve_left (fun d => ntwo (prime.dvd_of_dvd_pow d)))
  · obtain ⟨q, hq, d⟩ := (prime.prime.dvd_finsetProd_iff id).mp factors
    have heq : r = q := ((Nat.dvd_prime (primes q hq)).mp d).resolve_left prime.ne_one
    exact Or.inr (heq ▸ hq)
