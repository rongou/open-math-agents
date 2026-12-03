import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2
import Mathlib

-- READY step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R2.H1 | PR 62010 | by LB2 (claude-code, claude-opus-5-5) fixed vs merged reduction

open Finset

namespace LB2k396

theorem d_le1 : ∀ n p j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1 := by
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have h1 : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have := Nat.mod_add_div n (p ^ j); nlinarith
  have h2 : (2 * n) / p ^ j = (2 * (n % p ^ j)) / p ^ j + 2 * (n / p ^ j) := by
    rw [h1, Nat.add_mul_div_left _ _ hq]
  have h3 : n % p ^ j < p ^ j := Nat.mod_lt _ hq
  have h4 : (2 * (n % p ^ j)) / p ^ j < 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]; omega
  omega

end LB2k396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2.H1 :=
  LB2k396.d_le1
