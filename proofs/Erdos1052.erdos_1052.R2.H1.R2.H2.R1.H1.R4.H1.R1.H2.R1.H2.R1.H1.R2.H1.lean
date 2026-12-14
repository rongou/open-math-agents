import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro p hp d hd s
  let : Fact p.Prime := ⟨hp⟩
  let roots := Polynomial.nthRoots d (1 : ZMod p)
  apply le_trans (Finset.card_le_card (t := roots.toFinset) ?_)
  · exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots d _)
  · intro a ha
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_nthRoots hd).mpr
    rw [← (Finset.mem_filter.mp ha).2]
    exact pow_orderOf_eq_one a
