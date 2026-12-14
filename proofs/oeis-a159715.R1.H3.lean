-- oeis-a159715.R1: direct computation from a(n) = 2n 3^(n-2) for n >= 2.
import OMAReductions.R_oeis_a159715_R1
import Mathlib

open OMA.S_oeis_a159715

theorem OMA.solution : OMA.R_oeis_a159715_R1.H3 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega]
  unfold a
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [show k + 4 - 2 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega, show k + 2 - 2 = k by omega]
  push_cast; ring
