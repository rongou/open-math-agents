import OMAStatements.S_mo_235339

open OMA.S_mo_235339

open Set

theorem OMA.solution : type_of% @OMA.S_mo_235339.main := by
  intro M n c smooth
  let := c.toTopologicalSpace
  let := c.toChartedSpace
  show IsManifold _ _ M ∧ _
  refine ⟨?_, ?_⟩
  · apply isManifold_of_contDiffOn
    intro e e' he he'
    have he2 : e ∈ ⋃ (f : PartialEquiv M (EuclideanSpace ℝ (Fin n))) (hf : f ∈ c.atlas),
        ({c.openPartialHomeomorph f hf} : Set _) := he
    have he2' : e' ∈ ⋃ (f : PartialEquiv M (EuclideanSpace ℝ (Fin n))) (hf : f ∈ c.atlas),
        ({c.openPartialHomeomorph f hf} : Set _) := he'
    simp only [mem_iUnion, mem_singleton_iff] at he2 he2'
    obtain ⟨f, hf, rfl⟩ := he2
    obtain ⟨g, hg, rfl⟩ := he2'
    have key := smooth f g hf hg
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
      preimage_id, Function.comp_id, Function.id_comp]
    exact key
  · constructor
    · intro hT x y hxy
      obtain ⟨U', V', hU', hV', hxU', hyV', hUV'⟩ := t2_separation hxy
      let ex := c.openPartialHomeomorph (c.chartAt x) (c.chart_mem_atlas x)
      let ey := c.openPartialHomeomorph (c.chartAt y) (c.chart_mem_atlas y)
      refine ⟨ex '' (ex.source ∩ U'), ey '' (ey.source ∩ V'), ex.isOpen_image_source_inter hU',
        ey.isOpen_image_source_inter hV', ⟨x, ⟨c.mem_chart_source x, hxU'⟩, rfl⟩,
        ⟨y, ⟨c.mem_chart_source y, hyV'⟩, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro z ⟨⟨w, ⟨hwS, hwU⟩, hwz⟩, hzS⟩ ⟨⟨w', ⟨hwS', hwV⟩, hwz'⟩, hzS'⟩
      have h1 : w = z := ex.injOn hwS hzS hwz
      have h2 : w' = z := ey.injOn hwS' hzS' hwz'
      subst h1
      subst h2
      exact Set.disjoint_left.1 hUV' hwU hwV
    · intro h
      refine ⟨fun x y hxy => ?_⟩
      obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ := h x y hxy
      refine ⟨(c.chartAt x) ⁻¹' U ∩ (c.chartAt x).source,
        (c.chartAt y) ⁻¹' V ∩ (c.chartAt y).source, ?_, ?_, ⟨hxU, c.mem_chart_source x⟩, ⟨hyV, c.mem_chart_source y⟩, hd⟩
      · apply TopologicalSpace.GenerateOpen.basic
        simp only [mem_iUnion, mem_singleton_iff]
        exact ⟨_, c.chart_mem_atlas x, U, hU, rfl⟩
      · apply TopologicalSpace.GenerateOpen.basic
        simp only [mem_iUnion, mem_singleton_iff]
        exact ⟨_, c.chart_mem_atlas y, V, hV, rfl⟩
