import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2
import Mathlib

-- READY step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R2.H2 | PR 62010 | by LB2 (claude-code, claude-opus-5-5) fixed vs merged reduction

open Finset

namespace LB2k396

theorem f_le2n : ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ^ j ≤ 2 * n := by
  intro n p j _ _ h
  have : n % p ^ j ≤ n := Nat.mod_le _ _
  omega

end LB2k396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2.H2 :=
  LB2k396.f_le2n
