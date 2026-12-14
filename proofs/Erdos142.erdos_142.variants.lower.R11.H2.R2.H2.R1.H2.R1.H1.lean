import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1_H2_R1.H1 := by
  intro r hr S f
  obtain ⟨c, -, hc⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (s := S) (t := (Finset.univ : Finset (Fin r))) (f := f) (w := fun _ => r) (b := S.card)
    (fun _ _ => Finset.mem_univ _) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    (by
      first
      | simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact le_of_eq (Nat.mul_comm _ _)
      | simp [Nat.mul_comm])
  refine ⟨c, ?_⟩
  simp only [Finset.sum_const, smul_eq_mul] at hc
  first
  | (rw [Nat.mul_comm]; exact hc)
  | linarith
