import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.H2.R1.H1.R2.H1.R1.H2: a prime d other than 2 and q dividing both r+1 and t+1 would give d^2 dividing the squarefree product of the primes of S
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H2_R1_H1_R2_H1_R1.H2 := by
  intro q e a hq S hS hdvd r hr t ht hrt d hd hd2 hdq hdr hdt
  classical
  have h1 : (1 + r) * (1 + t) ∣ ∏ p ∈ S, (1 + p) := by
    have e1 := Finset.mul_prod_erase S (fun p => 1 + p) hr
    rw [← e1]
    exact mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun p => 1 + p)
      (Finset.mem_erase.mpr ⟨fun h => hrt h.symm, ht⟩))
  have hdr' : d ∣ 1 + r := by rwa [add_comm] at hdr
  have hdt' : d ∣ 1 + t := by rwa [add_comm] at hdt
  have h2 : d * d ∣ (1 + r) * (1 + t) := mul_dvd_mul hdr' hdt'
  have h3 : d * d ∣ (2 * (2 ^ a * q ^ e)) * ∏ p ∈ S, p := (h2.trans h1).trans hdvd
  have hcd2 : Nat.Coprime d 2 := (Nat.coprime_primes hd Nat.prime_two).mpr hd2
  have hcdq : Nat.Coprime d q := (Nat.coprime_primes hd hq).mpr hdq
  have hc : Nat.Coprime d (2 * (2 ^ a * q ^ e)) :=
    Nat.Coprime.mul_right hcd2 (Nat.Coprime.mul_right (Nat.Coprime.pow_right a hcd2) (Nat.Coprime.pow_right e hcdq))
  have hc2 : Nat.Coprime (d * d) (2 * (2 ^ a * q ^ e)) := Nat.Coprime.mul_left hc hc
  have h4 : d * d ∣ ∏ p ∈ S, p := hc2.dvd_of_dvd_mul_left h3
  have hdS : d ∈ S := by
    have h5 : d ∣ ∏ p ∈ S, p := (Dvd.intro _ rfl).trans h4
    obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finset_prod_iff hd.prime _).mp h5
    have e2 := (Nat.prime_dvd_prime_iff_eq hd (hS p hp)).mp hdp
    rw [e2]
    exact hp
  have e3 := Finset.mul_prod_erase S (fun p => p) hdS
  rw [← e3] at h4
  have h6 : d ∣ ∏ p ∈ S.erase d, p := Nat.dvd_of_mul_dvd_mul_left hd.pos h4
  obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finset_prod_iff hd.prime _).mp h6
  have hpm := Finset.mem_erase.mp hp
  exact hpm.1 ((Nat.prime_dvd_prime_iff_eq hd (hS p hpm.2)).mp hdp).symm
