import OMAStatements.S_mo_452588
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452588.main) := by
  rintro ⟨-, h, -⟩
  have key := h (ZMod 2) 5 [(0,1),(0,2),(1,2),(2,3),(3,4)] (by decide) (by decide)
    (fun h => absurd h (by decide)) 2 (by decide +kernel) {0,1,2,3} (by decide)
  revert key
  decide +kernel
