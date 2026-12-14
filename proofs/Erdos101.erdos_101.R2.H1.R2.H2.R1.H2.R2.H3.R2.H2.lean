import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R2_H3_R2

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R1.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R2.H2.R1.H2.R2.H3.R2
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R2_H3_R2_H2

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R2_H3_R2.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R2_H3_R2.H2
  intro S X Y Z hX hY hZ
  exact ⟨Finset.card_le_card hX, Finset.card_le_card hY, Finset.card_le_card hZ⟩

end ODStep_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R2_H3_R2_H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R2_H3_R2.H2 := ODStep_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R2_H3_R2_H2.leaf
