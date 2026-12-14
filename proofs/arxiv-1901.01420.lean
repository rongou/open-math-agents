import OMAStatements.S_arxiv_1901_01420

open OMA.S_arxiv_1901_01420
open Set Filter Topology
open scoped Pointwise

theorem somewhere_dense {G : Type} [TopologicalSpace G] [BaireSpace G]
    {x : G} (N : ℕ → Set G) (V : Set G)
    (h : (⋃ i : ℕ, ⋃ _ : N i ⊆ V, N i) ∈ 𝓝 x) :
    ∃ i, N i ⊆ V ∧ (interior (closure (N i))).Nonempty := by
  by_contra! hh
  have hm : IsMeagre (⋃ i : ℕ, ⋃ _ : N i ⊆ V, N i) := by
    apply isMeagre_iUnion
    intro i
    by_cases hsub : N i ⊆ V
    · simpa [hsub] using IsNowhereDense.isMeagre (hh i hsub)
    · simpa [hsub] using (IsMeagre.empty (X := G))
  obtain ⟨O, hsub, ho, hx⟩ := mem_nhds_iff.mp h
  exact not_isMeagre_of_isOpen ho ⟨x, hx⟩ (hm.mono hsub)

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_01420.main := by
  intro G _ _ _ _ _
  constructor
  · intro h x
    letI : TopologicalSpace.MetrizableSpace G := h
    obtain ⟨N, hN⟩ := (𝓝 x).exists_antitone_basis
    refine ⟨N, fun U hU => ?_⟩
    obtain ⟨i, hi⟩ := hN.mem_iff.mp hU
    exact mem_of_superset (hN.mem i) (fun y hy => mem_iUnion_of_mem i (mem_iUnion_of_mem hi hy))
  · intro h
    obtain ⟨N, hN⟩ := h (1 : G)
    let B (i : ℕ) := interior ((N i)⁻¹ * closure (N i))
    have hB : (𝓝 (1 : G)).HasBasis (fun i => (1 : G) ∈ B i) B := by
      refine ⟨fun U => ⟨?_, ?_⟩⟩
      · intro hU
        obtain ⟨V, hV, hVc, hVi, _⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU
        obtain ⟨i, hi, z, hz⟩ := somewhere_dense N V (hN V hV)
        obtain ⟨w, hw, hwN⟩ :=
          mem_closure_iff.mp (interior_subset hz) _ isOpen_interior hz
        refine ⟨i, ?_, ?_⟩
        · apply subset_interior_mul_right
          exact ⟨w⁻¹, by simpa using hwN, w, hw, inv_mul_cancel w⟩
        · exact interior_subset.trans ((Set.mul_subset_mul (Set.inv_subset_inv.mpr hi) (closure_minimal hi hVc)).trans (by rwa [hVi]))
      · rintro ⟨i, hi, hsub⟩
        exact mem_of_superset (isOpen_interior.mem_nhds hi) hsub
    letI := hB.isCountablyGenerated
    letI := IsTopologicalGroup.rightUniformSpace G
    letI : (uniformity G).IsCountablyGenerated := by
      rw [uniformity_eq_comap_nhds_one']
      infer_instance
    exact UniformSpace.metrizableSpace

