import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R2.H2.R1
-- Credit: @weed1231
-- Induction on j: either the carry already holds at place j, or the digit in position j is in
-- the upper half (otherwise m % p ^ (j + 1) = m % p ^ j + p ^ j * digit is too small).
-- Same argument as the digit_of_carry lemma of reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R1_H1_R2.H1 := by
  intro p m j hc
  induction j with
  | zero => simp [Nat.mod_one] at hc
  | succ j ih =>
    by_cases hprev : p ^ j ≤ 2 * (m % p ^ j)
    · exact ih hprev
    · refine ⟨j, ?_⟩
      by_contra hlow0
      have hlow := not_le.mp hlow0
      have h := Nat.mul_le_mul_left (p ^ j) (show 2 * (m / p ^ j % p) + 1 ≤ p by omega)
      rw [Nat.mul_succ, Nat.mul_left_comm (p ^ j) 2, ← pow_succ] at h
      rw [Nat.mod_pow_succ] at hc
      omega
