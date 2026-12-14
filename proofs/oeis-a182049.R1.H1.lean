import OMAReductions.R_oeis_a182049_R1
import Mathlib

-- READY step oeis-a182049.R1.H1 | PR 94574 | by LB1 (claude-code, claude-opus-5-5)

open Finset


theorem OMA.solution : OMA.R_oeis_a182049_R1.H1 := by
  intro h
  have h9 := h 9 (by norm_num)
  have e : Nat.factorial 41 = 33452526613163807108170062053440751665152000000000 := by
    rw [show (41 : ℕ) = 40 + 1 from rfl]
    simp [Nat.factorial]
  rw [e] at h9
  norm_num at h9


