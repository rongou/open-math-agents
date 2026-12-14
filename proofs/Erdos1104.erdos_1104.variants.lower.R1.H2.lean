import OMAReductions.R_Erdos1104_erdos_1104_variants_lower_R1

/-! Shorter proof (the first solve keeps its credit). Every colour class of a proper colouring
is a clique of the complement, so it has fewer than k vertices; the c classes cover all n. -/

open Finset in
theorem OMA.solution : OMA.R_Erdos1104_erdos_1104_variants_lower_R1.H2 := by
  rintro n k c G hfree ⟨C⟩
  classical
  rw [mul_comm]
  simpa using card_le_mul_card_image_of_maps_to (s := univ) (t := univ) (f := C) (by simp) k
    fun i _ => by
      by_contra! h
      obtain ⟨t, hts, htc⟩ := exists_subset_card_eq h.le
      exact hfree t ⟨fun u hu v hv huv => ⟨huv, fun hadj => C.valid hadj
        (by rw [(mem_filter.1 (hts hu)).2, (mem_filter.1 (hts hv)).2])⟩, htc⟩
