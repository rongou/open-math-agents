import OMAStatements.S_oeis_a338136
open OMA.S_oeis_a338136
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a338136.main) := fun h => by
  have : a 7702 ≤ 23 := Nat.sInf_le ⟨by decide, 2, by decide, by decide, by decide, 3, 11, by decide, by decide⟩
  rw [h.2 7702 ⟨by norm_num, by norm_num⟩ (by decide) (by decide)] at this
  omega
