import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R2.H1.R2
-- Credit: @azmiozgen
-- Proof: 2^a + 1 divides u (the factor at p = 2) and each odd part of 1 + q divides 1 + q, so the
-- left side divides 2^(a+1) * (c * prod q); it is odd, hence it divides c * prod q.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H2_R2.H2 := by
  intro c a S hc ha b u h
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hb0 : b ≠ 0 := mul_ne_zero (by positivity) hc0
  have hfac : b.factorization 2 = a := by
    show (2 ^ a * c).factorization 2 = a
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by rw [Nat.two_dvd_ne_zero]; exact Nat.odd_iff.1 hc)]
    simp
  have h2mem : 2 ∈ b.primeFactors :=
    Nat.support_factorization b ▸ Finsupp.mem_support_iff.2 (by omega)
  have hu : 2 ^ a + 1 ∣ u := by
    have := Finset.dvd_prod_of_mem (fun p => 1 + p ^ b.factorization p) h2mem
    simp only [hfac] at this
    rw [add_comm]; exact this
  have hS : (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ ∏ p ∈ S, (1 + p) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.ordCompl_dvd (1 + q) 2
  have hD : (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
    have h1 := mul_dvd_mul hu hS
    rw [h] at h1
    have e : 2 * b * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
      show 2 * (2 ^ a * c) * ∏ p ∈ S, p = _
      ring
    rwa [e] at h1
  have hodd : Nat.Coprime ((2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q))) (2 ^ (a + 1)) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.mul_left
    · have h2 : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)).symm
    · apply Nat.Coprime.prod_left
      intro q _
      exact (Nat.coprime_ordCompl Nat.prime_two (by omega)).symm
  exact hodd.dvd_of_dvd_mul_left hD
