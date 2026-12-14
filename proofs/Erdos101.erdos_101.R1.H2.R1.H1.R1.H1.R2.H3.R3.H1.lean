import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R2_H3_R3.H1 := by
  intro δ hδ n hn S T' hT
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcard_pos : (0 : ℝ) < (T'.card : ℝ) := lt_of_lt_of_le (by positivity) hT
  have hT_pos : 0 < T'.card := by exact_mod_cast hcard_pos
  have hT_ne : T'.Nonempty := Finset.card_pos.mp hT_pos
  refine ⟨hT_ne, ?_⟩
  rcases hT_ne with ⟨x, _⟩
  exact Finset.card_pos.mpr ⟨x.1.1, x.1.2⟩
