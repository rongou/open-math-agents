import OMAReductions.R_oeis_a401268_R1

/- Neither member of the twin pair can be divisible by 3. This fixes the
residue of p and hence both quotients in the six identities. -/
theorem OMA.solution : OMA.R_oeis_a401268_R1.H1 := by
  rintro p ⟨hp, hq⟩ h
  have hp3 := mt (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h.ne
  have hq3 := mt (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (by omega)
  have hdiv : 3 * ((p + 1) / 3) = p + 1 := by omega
  refine ⟨hdiv, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
