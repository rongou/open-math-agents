import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R1.H2.R3.H3.R3
-- Credit: @josusanmartin
-- Cardinality of a product.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H2 := by
  intro U V
  exact Finset.card_product U V
