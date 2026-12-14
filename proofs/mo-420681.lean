import OMAStatements.S_mo_420681

theorem OMA.solution : type_of% @OMA.S_mo_420681.main := by
  intro s hs hd hcover
  have uniquePart (x : ℝ) : ∃! i, x ∈ s i := by
    have hx : x ∈ ⋃ i, s i := by
      rw [hcover]
      exact Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    refine ⟨i, hi, ?_⟩
    intro j hj
    by_contra hji
    exact Set.disjoint_left.mp (hd hji) hj hi
  let e := Set.sigmaEquiv s uniquePart
  have sections (t : Set (Σ i, s i)) :
      MeasurableSet t ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' t) :=
    MeasurableSpace.measurableSet_iInf
  refine ⟨{ toEquiv := e, measurable_toFun := ?_, measurable_invFun := ?_ }, ?_⟩
  · intro t ht
    exact (sections _).mpr fun i => measurable_subtype_coe ht
  · intro t ht
    rw [← e.image_eq_preimage_symm, ← Set.iUnion_image_preimage_sigma_mk_eq_self t,
      Set.image_iUnion]
    refine MeasurableSet.iUnion fun i => ?_
    rw [Set.image_image]
    exact (MeasurableEmbedding.subtype_coe (hs i)).measurableSet_image' ((sections t).mp ht i)
  · exact continuous_sigma fun i => continuous_subtype_val
