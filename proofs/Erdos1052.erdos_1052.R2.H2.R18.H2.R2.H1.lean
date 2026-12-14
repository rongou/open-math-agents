import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2.H1 := by
  intro C a S oddC cop
  dsimp only
  intro primes balance
  have cpos : 0 < C := by obtain ⟨k,h⟩ := oddC; omega
  have p7 : Nat.Prime 7 := by decide
  have p43 : Nat.Prime 43 := by decide
  have c7 : Nat.Coprime 7 C := cop.coprime_dvd_left (by decide)
  have c43 : Nat.Coprime 43 C := cop.coprime_dvd_left (by decide)
  let b := 2^a * (7^3*C)
  have f7 : b.factorization 7 = 3 := by
    unfold b
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_mul (by decide) cpos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (p7.coprime_iff_not_dvd.mp c7),
      Nat.factorization_eq_zero_of_not_dvd (p7.coprime_iff_not_dvd.mp
        ((by decide : Nat.Coprime 7 2).pow_right a)), p7.factorization_pow]
    simp
  have mem7 : 7 ∈ b.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, f7]
    decide
  have du : 43 ∣ ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q) := by
    apply (p43.prime.dvd_finsetProd_iff _).2
    exact ⟨7, mem7, by rw [f7]; decide⟩
  have d := dvd_mul_of_dvd_left du (∏ p ∈ S, (1+p))
  rw [balance] at d
  have cb : Nat.Coprime 43 (2*b) :=
    (by decide : Nat.Coprime 43 2).mul_right
      (((by decide : Nat.Coprime 43 2).pow_right a).mul_right
        ((by decide : Nat.Coprime 43 (7^3)).mul_right c43))
  have ds := (p43.dvd_mul.mp d).resolve_left (p43.coprime_iff_not_dvd.mp cb)
  obtain ⟨p,hp,dp⟩ := (p43.prime.dvd_finsetProd_iff id).1 ds
  have eqp : 43 = p := ((Nat.dvd_prime (primes p hp)).1 dp).resolve_left (by decide)
  exact eqp ▸ hp
