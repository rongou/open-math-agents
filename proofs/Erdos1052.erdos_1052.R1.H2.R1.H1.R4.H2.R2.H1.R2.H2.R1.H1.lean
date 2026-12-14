import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4_H2_R2_H1_R2_H2_R1.H1 := by
  have hfin : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ padicValNat 2 n ≤ 24}.Finite := by
    have hsub : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ padicValNat 2 n ≤ 24} ⊆
        ⋃ k ∈ Finset.range 27, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k} := by
      intro n ⟨hn, hv⟩
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨n.primeFactors.card, by
        have hc := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
        omega, hn, rfl⟩
    exact (Set.Finite.biUnion (Finset.finite_toSet _) fun k _ =>
      OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k).subset hsub
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M, fun n hn _ _ _ _ _ hv => ?_⟩
  exact (Nat.div_le_self n _).trans (hM ⟨hn, hv⟩)
