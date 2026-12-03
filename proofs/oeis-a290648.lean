import OMAStatements.S_oeis_a290648
open OMA.S_oeis_a290648
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290648.main) := fun h => by
  have : a 5 ≤ 19 := by
    rw [a, if_neg (by decide)]
    exact Nat.sInf_le ⟨[(0, 0, false), (-1, 0, true), (-1, 0, false), (-1, -1, true), (0, -1, false)], by decide, rfl,
      by decide, by decide +kernel⟩
  rw [h] at this
  revert this
  decide +kernel
