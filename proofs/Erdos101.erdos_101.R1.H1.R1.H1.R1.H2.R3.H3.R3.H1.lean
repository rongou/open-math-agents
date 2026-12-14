import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R3
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3.H1
  intro η hη W1 W2 W3 h1 T hT hmem
  have hx : (1 : ℝ) ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) := by exact_mod_cast h1
  have hpos : (0 : ℝ) < η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 := mul_pos hη (pow_pos (by linarith) 2)
  have hTpos : 0 < T.card := by
    have : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le hpos hT
    exact_mod_cast this
  obtain ⟨e, he⟩ := Finset.card_pos.mp hTpos
  obtain ⟨a, b, c⟩ := hmem e he
  exact ⟨Finset.card_pos.mpr ⟨_, a⟩, Finset.card_pos.mpr ⟨_, b⟩, Finset.card_pos.mpr ⟨_, c⟩⟩

end ODStep_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3.H1 := ODStep_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3_H1.leaf
