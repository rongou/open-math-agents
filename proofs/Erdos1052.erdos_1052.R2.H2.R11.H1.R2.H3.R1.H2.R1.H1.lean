import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R11.H1.R2.H3.R1.H2.R1.H1: c is coprime to 2 and 3, so it divides the squarefree product over T and equals the product of the members of T dividing it
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H3_R1_H2_R1.H1 := by
  intro c a T hc hT hdvd
  classical
  have h2 : Nat.Coprime c 2 := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h
    have h5 := Nat.minFac_le_of_dvd (le_refl 2) h
    omega
  have h3 : Nat.Coprime c 3 := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h
    have h5 := Nat.minFac_le_of_dvd (by norm_num : 2 ≤ 3) h
    omega
  have hcop : Nat.Coprime c (2 ^ a * 19683) := by
    have e : (19683 : ℕ) = 3 ^ 9 := by norm_num
    rw [e]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right a h2) (Nat.Coprime.pow_right 9 h3)
  have hcT : c ∣ ∏ q ∈ T, q := hcop.dvd_of_dvd_mul_left hdvd
  refine ⟨T.filter (fun q => q ∣ c), Finset.filter_subset _ _, ?_⟩
  apply Nat.dvd_antisymm
  · apply Finset.prod_primes_dvd
    · intro q hq
      exact (hT q (Finset.mem_filter.mp hq).1).prime
    · intro q hq
      exact (Finset.mem_filter.mp hq).2
  · have hsplit : (∏ q ∈ T.filter (fun q => q ∣ c), q) * (∏ q ∈ T.filter (fun q => ¬ q ∣ c), q) = ∏ q ∈ T, q :=
      Finset.prod_filter_mul_prod_filter_not T (fun q => q ∣ c) (fun q => q)
    rw [← hsplit] at hcT
    have hcop2 : Nat.Coprime c (∏ q ∈ T.filter (fun q => ¬ q ∣ c), q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      obtain ⟨hqT, hqc⟩ := Finset.mem_filter.mp hq
      exact ((Nat.Prime.coprime_iff_not_dvd (hT q hqT)).mpr hqc).symm
    exact hcop2.dvd_of_dvd_mul_right hcT
