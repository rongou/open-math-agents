import OMAStatements.S_mo_243978

open Set Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243978.main) := by
  rintro ⟨γ, hγ, g, f, g', h', H⟩
  obtain ⟨_, hf, _, hd, he, _⟩ := H 0 (by simp)
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioc (0 : ℝ) 1)
    (by simp)).mp (hd.mono Ioc_subset_Icc_self)
  have : NeBot (𝓝[Ioc (0 : ℝ) 1] 0) := by
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    infer_instance
  have hle : γ ≤ h' 0 := ge_of_tendsto hh (mem_of_superset self_mem_nhdsWithin fun y hy => by
    simpa [slope_def_field, le_antisymm hf.2 hf.1] using
      (le_div_iff₀ hy.1).mpr (H y (Ioc_subset_Icc_self hy)).2.2.2.2.2)
  linarith
