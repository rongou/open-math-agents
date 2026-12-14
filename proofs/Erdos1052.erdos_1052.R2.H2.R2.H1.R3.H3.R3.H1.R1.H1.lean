import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H1_R1
import Mathlib
-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R1.H1.R2
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H1_R1.H1 := by
  intro c a S hc ha hS hbal
  have hu0 : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => by positivity
  generalize (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) = u at hbal hu0 ⊢
  obtain ⟨k, rfl⟩ := hc
  have hP : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hodd : ¬ 2 ∣ ∏ p ∈ S, p := fun h => by
    obtain ⟨p, hp, h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).1 h
    exact (hS p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS p hp).1).1 h2p ▸
      dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have hv := congrArg (fun x => x.factorization 2) hbal
  rw [Nat.factorization_mul hu0 (Finset.prod_ne_zero_iff.mpr fun p _ => by positivity),
    Nat.factorization_mul (by positivity) hP, Nat.factorization_prod fun p _ => by positivity] at hv
  simp [Nat.factorization_mul, Nat.factorization_eq_zero_of_not_dvd hodd,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * k + 1)] at hv
  omega
