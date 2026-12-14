import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R2.H2: the mod-3 dichotomy for 1 + p^e.
-- If p = 2 mod 3 and e is odd then 3 divides 1 + p^e; if p = 1 mod 3, or p = 2 mod 3 and e is even, it does not.
-- Proof copied from Playjasb2's merged proofs/Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R2.H1.lean
-- (itself adapted from SulkBash's original proof); the statement is identical.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R3.H1 := by
  intro p e
  constructor
  · rintro ⟨hp, ⟨k, rfl⟩⟩
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp,
      pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  · rintro (hp | ⟨hp, ⟨k, rfl⟩⟩)
    · simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp]
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp,
        ← two_mul, pow_mul, Nat.pow_mod]
      norm_num
