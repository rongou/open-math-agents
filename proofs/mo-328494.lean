import OMAStatements.S_mo_328494

open OMA.S_mo_328494

theorem OMA.solution : type_of% @OMA.S_mo_328494.main := by
  intro X _ _ Y _ _ n i hi U hU hiU r hr hri f g hg hclose
  have hK : IsCompact (Set.range i) := isCompact_range hi
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hiU
  constructor
  · filter_upwards [hclose δ hδ] with k hk
    have hsub : Set.range (g k) ⊆ U := by
      rintro _ ⟨y, rfl⟩
      exact hδU (Metric.mem_thickening_iff.2 ⟨i (f k y), ⟨f k y, rfl⟩, hk y⟩)
    refine ⟨hsub, ?_⟩
    exact hr.comp_continuous (hg k) (fun y => hsub ⟨y, rfl⟩)
  · intro ε hε
    have hca : ∀ a ∈ Set.range i, ContinuousAt r a :=
      fun a ha => hr.continuousAt (hU.mem_nhds (hiU ha))
    have hu := hK.uniformContinuousAt_of_continuousAt r hca (Metric.dist_mem_uniformity hε)
    obtain ⟨η, hη, hηu⟩ := Metric.mem_uniformity_dist.1 hu
    filter_upwards [hclose η hη] with k hk y
    have h1 := @hηu (i (f k y)) (g k y) (by rw [dist_comm]; exact hk y)
    have h2 : dist (r (i (f k y))) (r (g k y)) < ε := h1 ⟨f k y, rfl⟩
    rw [hri, dist_comm] at h2
    exact h2
