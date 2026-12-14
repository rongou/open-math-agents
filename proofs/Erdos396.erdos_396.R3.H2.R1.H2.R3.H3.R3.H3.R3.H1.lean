import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R3
import Mathlib

-- Step H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R3.H3.R3:
-- the `(k+1)`-th power of `p` divides `t * (k+1)!^(k+1)` when `p ≤ k+1`.
-- Proof from proofs/Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R2.H3.R3.H1.lean, which states the same
-- proposition (accepted upstream); it is reproduced here for this step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c173e4e6616713a672f06e1692f6e6f13864a246/proofs/Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R2.H3.R3.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R3.H1 := by
  intro k t p hp ht hpk
  have h1 : p ∣ (k + 1).factorial := hp.dvd_factorial.mpr hpk
  have h2 : p ^ (k + 1) ∣ (k + 1).factorial ^ (k + 1) := pow_dvd_pow_of_dvd h1 _
  exact Dvd.dvd.mul_left h2 t
