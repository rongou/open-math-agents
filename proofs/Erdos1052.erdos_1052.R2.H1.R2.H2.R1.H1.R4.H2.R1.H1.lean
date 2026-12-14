import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H2_R1

/-! Bounding the number of unitary divisor sum factors divisible by an odd prime. -/

open OMA.R_Erdos1052_erdos_1052_R2

private lemma full_exponent {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (e : ℕ) (hd : p ∣ 1 + q ^ (e % (p - 1))) : p ∣ 1 + q ^ e := by
  have hf := Nat.ModEq.pow_totient ((Nat.coprime_primes hq hp).mpr hne)
  rw [Nat.totient_prime hp] at hf
  have hpow : q ^ e ≡ q ^ (e % (p - 1)) [MOD p] := calc
    q ^ e = q ^ (e % (p - 1)) * (q ^ (p - 1)) ^ (e / (p - 1)) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ q ^ (e % (p - 1)) [MOD p] := by
      simpa using (hf.pow (e / (p - 1))).mul_left (q ^ (e % (p - 1)))
  exact ((hpow.add_left 1).dvd_iff dvd_rfl).mpr hd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H2_R1.H1 := by
  intro n p hn hp hodd
  let S := n.primeFactors.filter (fun q => q ≠ p ∧
    p ∣ 1 + q ^ (n.factorization q % (p - 1)))
  change S.card ≤ n.factorization p
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  have hsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hd : p ^ S.card ∣ ∏ q ∈ S, (1 + q ^ n.factorization q) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    obtain ⟨_, hne, hred⟩ := Finset.mem_filter.mp hq
    exact full_exponent (Nat.prime_of_mem_primeFactors (hsub hq)) hp hne _ hred
  have hall : p ^ S.card ∣ 2 * n := by
    rw [← hprod]
    exact hd.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  exact (hp.pow_dvd_iff_le_factorization hpos.ne').mp
    ((((Nat.coprime_primes hp Nat.prime_two).mpr hodd).pow_left S.card).dvd_of_dvd_mul_left hall)
