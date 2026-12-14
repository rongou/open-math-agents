import OMAReductions.R_oeis_a055940_R1
open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a055940_R1.H2 := by
  intro m _ hp hq
  have c := (Nat.coprime_primes hp hq).2 (by omega)
  refine ⟨by nlinarith, Nat.not_prime_mul (by omega) (by omega), ?_⟩
  simp [isMultiplicative_sigma.map_mul_of_coprime c, Nat.totient_mul c, Nat.totient_prime, sigma_one_apply, hp, hq]
  exact ⟨4*m, by rw [Nat.sub_eq_of_eq_add (by ring : _ = 25*m+15 + _)]; ring⟩

