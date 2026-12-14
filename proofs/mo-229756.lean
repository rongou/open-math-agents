import OMAStatements.S_mo_229756

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_229756.main := by
  intro G _ _ _ _ _ _ _ μ _ _ H hH hpos hfin
  refine ⟨H.isOpen_of_mem_nhds (mem_of_superset (div_mem_nhds_one_of_haar_pos_ne_top μ H hH hpos hfin) (div_subset_iff.2 fun x hx y hy ↦ H.div_mem hx hy)), ?_⟩
  obtain ⟨K, hKH, hK, hlarge⟩ :=
    hH.exists_lt_isCompact_of_ne_top hfin (ENNReal.half_lt_self hpos.ne' hfin)
  have hquot : K / K = H := by
    apply le_antisymm
    · exact div_subset_iff.2 fun x hx y hy ↦ H.div_mem (hKH hx) (hKH hy)
    · intro g hg
      obtain ⟨y, hy, hyK⟩ := not_disjoint_iff.1 (fun hd => by
        have h := measure_mono (μ := μ) (union_subset (s := g • K) (by rintro _ ⟨x, hx, rfl⟩; exact H.mul_mem hg (hKH hx)) hKH)
        rw [measure_union hd hK.measurableSet, measure_smul] at h
        exact (ENNReal.add_lt_add hlarge hlarge).not_ge (h.trans_eq (ENNReal.add_halves _).symm))
      obtain ⟨x, hxK, rfl⟩ := mem_smul_set.1 hy
      exact mem_div.2 ⟨g * x, hyK, x, hxK, mul_div_cancel_right _ _⟩
  rw [← hquot, div_eq_mul_inv]
  exact hK.mul hK.inv
