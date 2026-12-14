import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1_H2_R2

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R2.H1.R2.H2 (shorter proof; original by @josephcsoti)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R1_H2_R2.H1 := by
  intro S
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((S ×ˢ S).image fun x => (x.2 0 - x.1 0) / (x.1 1 - x.2 1))
  refine ⟨t, fun p hp q hq h => ?_⟩
  by_cases e : p 1 = q 1
  · ext i; fin_cases i <;> simp_all
  · exact (ht (Finset.mem_image.2 ⟨(p, q), by simp [hp, hq], by
      rw [div_eq_iff (sub_ne_zero.2 e)]; linarith⟩)).elim
