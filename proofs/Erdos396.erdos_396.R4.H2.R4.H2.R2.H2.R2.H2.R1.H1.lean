import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R4.H2.R2.H2.R2.H2.R1.H1: take y as the product of p^(e_p/g) over the prime factors; g divides every exponent, so y^g rebuilds m, and y is neither 0 nor 1
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2_H2_R1.H1 := by
  intro X m hX hm g
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hX
  have hgd : ∀ p ∈ m.primeFactors, g ∣ m.factorization p := by
    intro p hp
    exact (Nat.gcd_dvd_right X _).trans (Finset.gcd_dvd hp)
  have hprod : (∏ p ∈ m.primeFactors, p ^ (m.factorization p / g)) ^ g = m := by
    rw [← Finset.prod_pow]
    have h1 : ∀ p ∈ m.primeFactors, (p ^ (m.factorization p / g)) ^ g = p ^ m.factorization p := by
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (hgd p hp)]
    rw [Finset.prod_congr rfl h1]
    have h2 := Nat.factorization_prod_pow_eq_self (show m ≠ 0 by omega)
    rw [Finsupp.prod, Nat.support_factorization] at h2
    exact h2
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / g), ?_, hprod.symm⟩
  by_contra hy
  have hy' : (∏ p ∈ m.primeFactors, p ^ (m.factorization p / g)) = 0 ∨ (∏ p ∈ m.primeFactors, p ^ (m.factorization p / g)) = 1 := by omega
  rcases hy' with h | h
  · rw [h, zero_pow (by omega)] at hprod
    omega
  · rw [h, one_pow] at hprod
    omega
