import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1.H1 := by
  intro k k' B n L h ⟨a, b⟩
  have s p := Finset.sum_le_sum_of_subset (f := fun i => padicValNat p (n - i)) (Finset.range_mono (by omega : k' + 1 ≤ k + 1))
  exact ⟨fun p q r => ⟨(a p q r).1, (s p).trans (a p q r).2⟩, fun p q r => (s p).trans (b p q r)⟩
