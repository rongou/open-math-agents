import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R3_H2_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H1_R3_H2_R3.H2 := by
  intro c a S hcodd ha hS heq
  have hc0 : c ≠ 0 := hcodd.pos.ne'
  have h2notc : ¬ 2 ∣ c := hcodd.not_two_dvd_nat
  have h2mem : 2 ∈ (2 ^ a * c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, by positivity⟩
  have hb_fac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd h2notc, add_zero]
  have hdvd_u : 1 + 2 ^ a ∣ ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) := by
    have hmem_dvd := Finset.dvd_prod_of_mem (fun p => 1 + p ^ (2 ^ a * c).factorization p) h2mem
    rwa [hb_fac2] at hmem_dvd
  have hdvd_rhs : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (c * (∏ p ∈ S, p)) := by
    have hrw : 2 ^ (a + 1) * (c * (∏ p ∈ S, p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
      rw [pow_succ']; ring
    rw [hrw, ← heq, add_comm]
    exact dvd_mul_of_dvd_left hdvd_u _
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := by
    obtain ⟨k, hk⟩ := dvd_pow_self (2 : ℕ) (by omega : a ≠ 0)
    exact (Nat.coprime_two_right.mpr ⟨k, by omega⟩).pow_right _
  exact hcop.dvd_of_dvd_mul_left hdvd_rhs
