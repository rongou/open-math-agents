import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2.H3 := by
  intro K
  have finite := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R5.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (finite.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hk
  exact hA ⟨n, Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr hk) ⟨hn, rfl⟩, rfl⟩
