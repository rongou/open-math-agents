import OMAStatements.S_oeis_a340493

open OMA.S_oeis_a340493

theorem OMA.solution : type_of% @OMA.S_oeis_a340493.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    have hp : partitionCount m ≤ partitionCount (m + 1) := by
      let f : Nat.Partition m → Nat.Partition (m + 1) := fun p =>
        { parts := 1 ::ₘ p.parts
          parts_pos := by
            intro i hi
            rcases Multiset.mem_cons.mp hi with h | h
            · omega
            · exact p.parts_pos h
          parts_sum := by simp [p.parts_sum, Nat.add_comm] }
      apply Fintype.card_le_of_injective f
      intro p q h
      apply Nat.Partition.ext
      exact (Multiset.cons_inj_right 1).mp (congrArg Nat.Partition.parts h)
    have hc : columnCount m ≤ columnCount (m + 1) := by
      unfold columnCount
      rw [Finset.sum_range_succ]
      omega
    have hs : table m ⊆ table (m + 1) :=
      Finset.product_subset_product (Finset.range_subset_range.mpr hp)
        (Finset.range_subset_range.mpr hc)
    have ht (k : ℕ) : (table k).card = cumulative k := by
      simp [table, cumulative]
    unfold OMA.S_oeis_a340493.sequence sectionCells
    rw [Nat.succ_sub_one, Finset.card_sdiff_of_subset hs, ht, ht]
