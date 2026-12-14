import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro A E _ _ x B hB
  have sub : B ⊆ (Finset.univ : Finset (E × Fin 4 × A)).image
      (fun p => Function.update (x p.1) p.2.1 p.2.2) := by
    intro q hq
    obtain ⟨e, i, h⟩ := hB q hq
    refine Finset.mem_image.mpr ⟨(e, i, q i), Finset.mem_univ _, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, h j hj]
  have := (Finset.card_le_card sub).trans Finset.card_image_le
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
  calc B.card ≤ Fintype.card E * (4 * Fintype.card A) := this
    _ = 4 * Fintype.card E * Fintype.card A := by ring
