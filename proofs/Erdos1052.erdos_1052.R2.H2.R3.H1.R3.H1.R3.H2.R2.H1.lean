import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2

-- Shorter proof: @br4ndyc0ke; first-solve credit is preserved.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2.H1 := by
  intro n S hn h
  simpa using Finset.card_le_card (show S.filter (fun p => p ∣ n) ⊆ Finset.Icc 1 n from
    fun p hp => Finset.mem_Icc.mpr ⟨h p (Finset.mem_filter.1 hp).1,
      Nat.le_of_dvd hn (Finset.mem_filter.1 hp).2⟩)
