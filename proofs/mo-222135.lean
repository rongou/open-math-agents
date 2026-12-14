import OMAStatements.S_mo_222135
open OMA.S_mo_222135
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222135.main) := fun h => by
  have : minEdges 6 4 3 ≤ 9 := Nat.sInf_le ⟨Finset.univ.filter fun (l, r) => r.val = l.val % 3 ∨ (3 ≤ l.val ∧ r.val = 3), by unfold KNbhd; decide +kernel, by decide +kernel⟩
  rw [h] at this <;> omega
