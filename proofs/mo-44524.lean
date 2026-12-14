import OMAStatements.S_mo_44524
open OMA.S_mo_44524 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_44524.main) := fun h => by
  have := h 6 5 (by norm_num) (by norm_num)
  have : minSquares 6 5 ≤ 5 := Nat.sInf_le ⟨[(0, 0, 3), (3, 0, 3), (0, 3, 2), (2, 3, 2), (4, 3, 2)], by unfold IsTiling; decide, rfl⟩
  simp [euclidCount] at *
  omega
