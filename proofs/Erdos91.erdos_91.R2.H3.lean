import OMAReductions.R_Erdos91_erdos_91_R2

-- Step Erdos91.erdos_91.R2.H3: eventual nonsimilar optimal
-- pairs refute the unique-minimizer property.

open Filter in
theorem OMA.solution : OMA.R_Erdos91_erdos_91_R2.H3 := by
  rintro ⟨N, hN⟩
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn hU => ?_⟩
  obtain ⟨A, B, hA, hB, hAB⟩ := hN n hn
  exact hAB (hU A B hA hB)
