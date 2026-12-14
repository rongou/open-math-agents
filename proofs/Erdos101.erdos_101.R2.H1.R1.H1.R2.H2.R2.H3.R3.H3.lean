import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R3.H3 := by
  intro ρ hρ S S1 S2 S3 hS T' hT hmem
  have hS' : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hpos : (0 : ℝ) < T'.card := lt_of_lt_of_le (mul_pos hρ (pow_pos hS' 2)) hT
  have hne : T'.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨e, he⟩ := hne
  obtain ⟨h1, h2, h3⟩ := hmem e he
  exact ⟨Finset.card_pos.mpr ⟨_, h1⟩, Finset.card_pos.mpr ⟨_, h2⟩, Finset.card_pos.mpr ⟨_, h3⟩⟩
