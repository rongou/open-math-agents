import OMAReductions.R_mse_69180_R1

open OMA.S_mse_69180

theorem OMA.solution : OMA.R_mse_69180_R1.H2 := by
  intro u v s t x L k hu hv hs ht strict hx hy
  by_contra! hn
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := mem_openSegment_of_ne_left_right hn.1.symm hn.2.symm hx
  have below : L (a • u + b • v) < k := calc
    L (a • u + b • v) = a * L u + b * L v := by simp
    _ < a * k + b * k := by
      rcases strict with h | h
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha) (mul_le_mul_of_nonneg_left hv hb.le)
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu ha.le) (mul_lt_mul_of_pos_left h hb)
    _ = k := by rw [← add_mul, hab, one_mul]
  have above : k ≤ L (a • u + b • v) :=
    (convex_halfSpace_ge L.isLinear k).segment_subset hs ht hy
  exact (not_lt_of_ge above) below
