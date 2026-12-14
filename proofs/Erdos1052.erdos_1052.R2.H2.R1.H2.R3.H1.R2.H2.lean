import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2
import Mathlib

-- Proof of step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R3.H2
-- Credit: @DPS0340

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2.H2 := by
  intro D k a T _hD _ha hT hbal p hpT r hr hr3 hrp
  have b : r ∣ (2 ^ a + 1) * (∏ q ∈ T, (1 + q)) :=
    (hrp.trans (Finset.dvd_prod_of_mem (fun q => 1 + q) hpT)).trans (dvd_mul_left _ _)
  rw [hbal, mul_assoc] at b
  have e : r ≠ 2 := by omega
  have d : Nat.Coprime r (2 ^ (a + 1 - k)) :=
    (hr.coprime_iff_not_dvd.mpr fun h =>
      e ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)).pow_right _
  have c : r ∣ D * ∏ q ∈ T, q := d.dvd_of_dvd_mul_left b
  rcases hr.dvd_mul.mp c with hD' | hP'
  · exact Or.inl hD'
  · obtain ⟨q, hqT, hrq⟩ := (hr.prime.dvd_finsetProd_iff id).mp hP'
    have f : r = q := (Nat.prime_dvd_prime_iff_eq hr (hT q hqT).1).mp hrq
    exact Or.inr (f ▸ hqT)
