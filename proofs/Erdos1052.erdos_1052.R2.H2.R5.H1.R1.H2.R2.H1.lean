import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R1_H2_R2.H1 := by
  intro c a u S primes balance p hp q hq
  obtain ⟨hne, hfactor⟩ := Finset.mem_erase.mp hq
  have prime := Nat.prime_of_mem_primeFactors hfactor
  have divides := Nat.dvd_of_mem_primeFactors hfactor
  by_cases hc : q ∣ c
  · exact Or.inl hc
  have htwo : ¬ q ∣ 2 := fun h =>
    hne (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left prime.ne_one)
  have core : ¬ q ∣ 2 * (2 ^ a * c) := by
    intro h
    have h' := (prime.dvd_mul.mp h).resolve_left htwo
    exact htwo (prime.dvd_of_dvd_pow ((prime.dvd_mul.mp h').resolve_right hc))
  have transfer {d : ℕ} (hd : d ∣ 1 + p) :
      d ∣ (2 * (2 ^ a * c)) * ∏ r ∈ S, r := by
    rw [← balance]
    exact dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem (fun r => 1 + r) hp)) _
  have in_product := (prime.dvd_mul.mp (transfer divides)).resolve_left core
  obtain ⟨r, hr, hqr⟩ := (prime.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp in_product
  have eqr := ((Nat.dvd_prime (primes r hr)).mp hqr).resolve_left prime.ne_one
  have hmem : q ∈ S := eqr ▸ hr
  refine Or.inr ⟨hmem, ?_⟩
  intro square
  have h := transfer square
  rw [← Finset.mul_prod_erase S (fun r : ℕ => r) hmem, pow_two] at h
  change q * q ∣ (2 * (2 ^ a * c)) * (q * ∏ r ∈ S.erase q, r) at h
  rw [mul_left_comm] at h
  have tail := (prime.dvd_mul.mp ((Nat.mul_dvd_mul_iff_left prime.pos).mp h)).resolve_left core
  obtain ⟨s, hs, hqs⟩ := (prime.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp tail
  obtain ⟨hsq, hsS⟩ := Finset.mem_erase.mp hs
  exact hsq (((Nat.dvd_prime (primes s hsS)).mp hqs).resolve_left prime.ne_one).symm
