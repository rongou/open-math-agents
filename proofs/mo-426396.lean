import OMAStatements.S_mo_426396
open Multiset

theorem OMA.solution : type_of% @OMA.S_mo_426396.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e : {π : Nat.Partition (m + 1) // 1 ∈ π.parts} ≃ Nat.Partition m :=
    { toFun := fun π => ⟨π.1.parts.erase 1, fun hi => π.1.parts_pos (mem_of_mem_erase hi), by
        have h := sum_erase π.2
        rw [π.1.parts_sum] at h
        omega⟩
      invFun := fun σ => ⟨⟨1 ::ₘ σ.parts, fun hi => by
          rcases mem_cons.1 hi with h | h
          · omega
          · exact σ.parts_pos h, by
          have h := σ.parts_sum
          simp only [sum_cons]
          omega⟩, by simp⟩
      left_inv := fun π => by
        apply Subtype.ext
        apply Nat.Partition.ext
        exact cons_erase π.2
      right_inv := fun σ => by
        apply Nat.Partition.ext
        exact erase_cons_head 1 σ.parts }
  rw [← Fintype.card_congr e, add_comm, ← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl (fun π : Nat.Partition (m + 1) => 1 ∈ π.parts))
