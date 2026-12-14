import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1_H2_R1.H1 := by
  intro r hr hp hlarge
  have factor (k : ℕ) : ∃ b : ℕ,
      16^(2*k+1)+1 = 17*b ∧ b % 17 = (2*k+1) % 17 := by
    induction k with
    | zero => exact ⟨1, rfl, rfl⟩
    | succ k ih =>
      obtain ⟨b, hb, hmod⟩ := ih
      refine ⟨256*b-15, ?_, ?_⟩
      · rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
        norm_num
        omega
      · have : 0 < b := by omega
        omega
  obtain ⟨k, hk⟩ := hr
  obtain ⟨b, hb, hmod⟩ := factor k
  refine ⟨b, ?_, ?_⟩
  · rw [pow_mul, hk]
    exact hb
  · intro hd
    have hd' : 17 ∣ r := Nat.dvd_of_mod_eq_zero (by
      rw [hk, ← hmod]
      exact Nat.mod_eq_zero_of_dvd hd)
    rcases (Nat.dvd_prime hp).mp hd' with h | h <;> omega
