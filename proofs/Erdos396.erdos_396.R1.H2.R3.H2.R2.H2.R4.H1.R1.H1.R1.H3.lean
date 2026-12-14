import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1.H3 := by
  intro a b p _hp hpb hpq
  have hg : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have hpa : p ∣ a := hpq.trans (Nat.div_dvd_of_dvd hg)
  have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
  have h := Nat.mul_dvd_mul hpg hpq
  rw [Nat.mul_div_cancel' hg] at h
  rw [pow_two]
  exact h
