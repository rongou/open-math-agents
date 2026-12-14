import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib
open EuclideanGeometry
-- Step Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R2.H3.R1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro X Y B hB
  classical
  exact (Finset.card_le_card (t := (X ×ˢ Y).image fun q : ℝ² × ℝ² => line[ℝ, q.1, q.2])
    fun L hL => let ⟨x, hx, y, hy, he⟩ := hB L hL
    Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, he.symm⟩).trans
    (Finset.card_image_le.trans (Finset.card_product X Y).le)
