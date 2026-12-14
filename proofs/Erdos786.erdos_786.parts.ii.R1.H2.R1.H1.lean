import OMAReductions.R_Erdos786_erdos_786_parts_ii_R1_H2_R1

/-!
With the density bound dropped (the case `k = 1`), the empty set is a witness:
its only subset is `∅`, so any two subsets `a, b ⊆ ∅` are equal and have equal cardinalities.
-/

theorem OMA.solution : OMA.R_Erdos786_erdos_786_parts_ii_R1_H2_R1.H1 := by
  intro N
  refine ⟨∅, by simp, ?_⟩
  intro a b ha hb _ _
  rw [Finset.subset_empty.mp ha, Finset.subset_empty.mp hb]
