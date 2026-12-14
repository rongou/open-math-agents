import OMAReductions.R_oeis_a114698_R1
import Mathlib

open OMA.S_oeis_a114698

-- oeis-a114698.R1.H2: for k >= 3 all three terms use the linear branch 20n - 22.
theorem OMA.solution : OMA.R_oeis_a114698_R1.H2 := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  rw [show j + 3 - 1 = j + 2 by omega]
  unfold a
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  push_cast; ring
