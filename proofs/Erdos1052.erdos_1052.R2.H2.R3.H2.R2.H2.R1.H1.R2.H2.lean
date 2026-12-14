import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2

/-! Modulo-three dichotomy. -/

-- Builds on @harrisonsmoove's proof and pending shortening #86949.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2.H2 := by
  intro p e
  refine ⟨fun ⟨h, ho⟩ => ?_, ?_⟩
  · simpa using (by omega : 3 ∣ 1+p).trans (ho.nat_add_dvd_pow_add_pow 1 p)
  · rintro (h | ⟨h, r, rfl⟩) <;>
      simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h, ← two_mul, pow_mul]
