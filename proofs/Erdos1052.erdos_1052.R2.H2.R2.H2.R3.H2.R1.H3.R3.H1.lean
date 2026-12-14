-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R1.H3.R3.H1
-- Credit: @filandra (clone of merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H1)

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1_H3_R3
open Nat

-- Shorter proof. Credit: @mhismail3, following @SulkBash's proof of the same dichotomy (Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H1).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1_H3_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨hp, ⟨k, rfl⟩⟩
    rw [dvd_iff_mod_eq_zero, add_mod, pow_mod, hp,
      pow_succ, pow_mul, mul_mod, pow_mod]
    norm_num
  · rintro (hp | ⟨hp, ⟨k, rfl⟩⟩)
    · simp [dvd_iff_mod_eq_zero, add_mod, pow_mod, hp]
    · rw [dvd_iff_mod_eq_zero, add_mod, pow_mod, hp,
        ← two_mul, pow_mul, pow_mod]
      norm_num
