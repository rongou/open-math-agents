import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R3
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3.H1
  intro δ hδ n hn S T' hT
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < δ * (n : ℝ) ^ 2 := mul_pos hδ (pow_pos (by linarith) 2)
  have hc : 0 < T'.card := by
    have : (0 : ℝ) < (T'.card : ℝ) := lt_of_lt_of_le hpos hT
    exact_mod_cast this
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hc
  exact ⟨⟨t, ht⟩, Finset.card_pos.mpr ⟨t.1.1, t.1.2⟩⟩

end ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3.H1 := ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R3_H1.leaf
