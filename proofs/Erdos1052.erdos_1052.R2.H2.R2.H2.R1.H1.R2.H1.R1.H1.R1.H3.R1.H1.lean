import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1_H3_R1.H1 := by
  intro c a hc ha
  have hc0 : c ≠ 0 := by
    obtain ⟨k, hk⟩ := hc
    omega
  have h2c : ¬ 2 ∣ c := by
    intro h
    obtain ⟨k, hk⟩ := hc
    obtain ⟨m, hm⟩ := h
    omega
  have hpa : 2 ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul hpa hc0, Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
    exact (Finset.insert_eq 2 _).symm
  have h2not : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hf2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul hpa hc0, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd h2c]
    simp
  have hfs : ∀ s ∈ c.primeFactors, (2 ^ a * c).factorization s = c.factorization s := by
    intro s hs
    have hs2 : s ≠ 2 := fun h => h2not (by rw [← h]; exact hs)
    rw [Nat.factorization_mul hpa hc0, Finsupp.add_apply, Nat.factorization_pow,
      Finsupp.smul_apply, Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply,
      if_neg (Ne.symm hs2)]
    simp
  rw [hpf, Finset.prod_insert h2not, hf2, add_comm 1 (2 ^ a)]
  congr 1
  exact Finset.prod_congr rfl (fun s hs => by rw [hfs s hs])
