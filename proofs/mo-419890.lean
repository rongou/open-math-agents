import OMAStatements.S_mo_419890
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_419890.main := by
  refine ⟨fun A B => ⟨_, fun z => Iff.rfl, fun C hC => funext fun z => propext (hC z)⟩, ?_, ?_⟩
  · intro A B a b
    constructor
    · rintro ⟨a', ha, b', hb, h⟩
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 h
      exact ⟨h1 ▸ ha, h2 ▸ hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨a, ha, b, hb, rfl⟩
  · intro s t z
    rw [ZFSet.mem_prod]
    simp [OMA.S_mo_419890.classProd, eq_comm]
