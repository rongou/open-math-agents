import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R1

open Filter Topology

-- A sequence tending to one and its shift are both eventually nonzero.
theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R1.H3 := by
  intro a g ha hg _
  have shift := tendsto_add_atTop_nat 1
  have h := ((ha.comp shift).mul hg).div ha one_ne_zero
  simp at h
  apply h.congr'
  filter_upwards [ha.eventually_ne one_ne_zero, shift.eventually (ha.eventually_ne one_ne_zero)]
    with k hk hs
  obtain ⟨hak, hgk⟩ := div_ne_zero_iff.mp hk
  have hgks := (div_ne_zero_iff.mp hs).2
  simp
  field_simp
