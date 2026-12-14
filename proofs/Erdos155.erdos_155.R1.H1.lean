import OMAReductions.R_Erdos155_erdos_155_R1

/-!
# F(N + 1) ≤ F(N) + 1

Shorter proof (the first solve keeps its credit). For every Sidon set B ⊆ {1, …, N + 1},
B \ {N + 1} is a Sidon subset of {1, …, N} with at least |B| - 1 elements.
-/

open Filter Erdos155 in
theorem OMA.solution : OMA.R_Erdos155_erdos_155_R1.H1 := by
  intro k _ _
  obtain rfl : k = 1 := by omega
  refine .of_forall fun N => Finset.sup_le fun B hB => ?_
  simp at hB
  have := Finset.pred_card_le_card_erase (s := B) (a := N + 1)
  refine (by omega : B.card ≤ (B.erase (N + 1)).card + 1).trans
    (Nat.add_le_add_right (Finset.le_sup (f := Finset.card) ?_) 1)
  simp
  refine ⟨fun x hx => ?_, Set.IsSidon.subset hB.2 (by simp)⟩
  have := hB.1 (Finset.mem_of_mem_erase hx)
  have := Finset.ne_of_mem_erase hx
  simp at *
  omega
