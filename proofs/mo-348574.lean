import OMAStatements.S_mo_348574
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348574.main) := by
  intro h
  have hβ : OMA.S_mo_348574.IsBetaStructure (⊥ : TopologicalSpace (OnePoint ℕ)) inferInstance := by
    unfold OMA.S_mo_348574.IsBetaStructure
    refine ⟨⟨inferInstance, inferInstance⟩, bot_le, ?_⟩
    intro x U _ hx
    refine ⟨{x}, @isOpen_discrete _ ⊥ (discreteTopology_bot _) _, Set.mem_singleton x, ?_⟩
    rw [closure_singleton]
    exact Set.singleton_subset_iff.mpr hx
  have h1 := h (OnePoint ℕ) ⊥ ⟨_, hβ⟩
  unfold OMA.S_mo_348574.IsBetaStructure at h1
  obtain ⟨⟨_, hT2⟩, _, _⟩ := h1
  have key : ∀ U : Set (OnePoint ℕ),
      TopologicalSpace.GenerateOpen {U : Set (OnePoint ℕ) | @IsCompact _ ⊥ Uᶜ} U →
      U.Nonempty → Uᶜ.Finite := by
    intro U hU
    induction hU with
    | basic s hs =>
      intro _
      exact @IsCompact.finite_of_discrete _ ⊥ _ (discreteTopology_bot _) hs
    | univ => intro _; simp
    | inter s t _ _ ihs iht =>
      intro hne
      rw [Set.compl_inter]
      exact (ihs (hne.mono Set.inter_subset_left)).union (iht (hne.mono Set.inter_subset_right))
    | sUnion S _ ih =>
      rintro ⟨x, s, hsS, hxs⟩
      exact (ih s hsS ⟨x, hxs⟩).subset
        (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hsS))
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ :=
    @t2_separation (OnePoint ℕ)
      (TopologicalSpace.generateFrom {U : Set (OnePoint ℕ) | @IsCompact _ ⊥ Uᶜ}) hT2
      (OnePoint.infty : OnePoint ℕ) ((0:ℕ) : OnePoint ℕ) (by simp)
  have hfu := key u hu ⟨_, hxu⟩
  have hfv := key v hv ⟨_, hyv⟩
  have hfin : (Set.univ : Set (OnePoint ℕ)).Finite := by
    refine (hfu.union hfv).subset ?_
    intro z _
    by_contra hz
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hz
    exact Set.disjoint_left.mp huv hz.1 hz.2
  exact Set.infinite_univ hfin
