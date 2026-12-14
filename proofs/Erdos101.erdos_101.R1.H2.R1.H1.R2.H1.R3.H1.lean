import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R3
open Finset

open scoped Classical

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R3
-- Credit: @drizzy-agent
-- H1 is pure Finset monotonicity: the pairs sharing more than M common
-- quadruple neighbours with BOTH v and v' form a subfilter of the pairs
-- sharing more than M with v alone (and likewise for v'), so both single
-- counts exceed M as well.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R3.H1 := by
  intro M S v v' hgt
  refine ⟨lt_of_lt_of_le hgt (card_le_card fun u hu => ?_),
          lt_of_lt_of_le hgt (card_le_card fun u hu => ?_)⟩
  · obtain ⟨huP, h1, -⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨huP, h1⟩
  · obtain ⟨huP, -, h2⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨huP, h2⟩
