import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2

/-!
# Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H1

`E ⊆ range T` gives `|range T \ E| + |E| = T`, so `|E| + m < T` is `m < |range T \ E|`.
-/

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R1
-- Credit: @SulkBash

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2.H3 := by
  intro T m E hE h
  have hc := Finset.card_sdiff_add_card_eq_card hE
  rw [Finset.card_range] at hc
  omega
