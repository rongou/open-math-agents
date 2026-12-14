import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R9.H1.R2.H2.R1.H2.R1.H3: the product over the prime factors of 2^a*c splits off the factor 1+2^a when c is odd
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H2_R1_H2_R1.H3 := by
  intro c a hc ha
  show (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) = (1+2^a)*(∏ q ∈ c.primeFactors, (1+q^c.factorization q))
  have hc2 : ¬ 2 ∣ c := by
    obtain ⟨k, hk⟩ := hc
    omega
  have hc0 : c ≠ 0 := by
    intro h0
    exact hc2 (h0 ▸ dvd_zero 2)
  have h2a : (2:ℕ)^a ≠ 0 := by positivity
  have h2c : 2 ∉ c.primeFactors := fun h => hc2 (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2^a*c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a hc0, Nat.primeFactors_prime_pow (by omega) Nat.prime_two, Finset.insert_eq]
  have hf2 : (2^a*c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a hc0, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hc2]
    simp
  have hfq : ∀ q ∈ c.primeFactors, (2^a*c).factorization q = c.factorization q := by
    intro q hq
    have hq2 : q ≠ 2 := fun h => h2c (h ▸ hq)
    have hqp := Nat.prime_of_mem_primeFactors hq
    have h0 : (2:ℕ).factorization q = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 hd)
    rw [Nat.factorization_mul h2a hc0, Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, h0]
    simp
  rw [hpf, Finset.prod_insert h2c, hf2]
  congr 1
  exact Finset.prod_congr rfl (fun q hq => by rw [hfq q hq])
