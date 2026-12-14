import OMAStatements.S_arxiv_2106_00618

open Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00618.main := by
  classical
  intro S hS
  let underlying : S → Ultrafilter ℕ := fun u => u.val.val
  have hinducing : IsInducing underlying := by
    change IsInducing
      ((Subtype.val : OMA.S_arxiv_2106_00618.FreeUltrafilter → Ultrafilter ℕ) ∘
        (Subtype.val : S → OMA.S_arxiv_2106_00618.FreeUltrafilter))
    exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
  rw [discreteTopology_iff_isOpen_singleton]
  constructor
  · rintro ⟨A, hA, hDisjoint⟩ u
    have hopen := (ultrafilter_isOpen_basic (A u)).preimage hinducing.continuous
    have heq : underlying ⁻¹' {w : Ultrafilter ℕ | A u ∈ w} = {u} := by
      ext v
      change A u ∈ v.val.val ↔ v ∈ ({u} : Set S)
      rw [Set.mem_singleton_iff]
      constructor
      · intro hv
        by_contra hne
        exact (Ultrafilter.ne_empty_of_mem (f := v.val.val) (Filter.inter_mem hv (hA v)))
          (Set.disjoint_iff_inter_eq_empty.mp (hDisjoint (fun huv => hne huv.symm)))
      · intro hv
        simpa only [hv] using hA u
    exact heq ▸ hopen
  · intro hOpen
    have hBasis := ultrafilterBasis_is_basis.isInducing hinducing
    have hisolate (u : S) :
        ∃ A : Set ℕ, A ∈ u.val.val ∧ ∀ v : S, A ∈ v.val.val → v = u := by
      obtain ⟨_, ⟨_, ⟨A, rfl⟩, rfl⟩, hu, hsub⟩ :=
        hBasis.exists_subset_of_mem_open (Set.mem_singleton u) (hOpen u)
      exact ⟨A, hu, fun v hv => Set.mem_singleton_iff.mp (hsub (a := v) hv)⟩
    choose A hA hisolated using hisolate
    obtain ⟨e, he⟩ := Set.countable_iff_exists_injective.mp hS
    let B (u : S) : Set ℕ := A u ∩ ⋂ v ∈ {v : S | e v < e u}, (A v)ᶜ
    refine ⟨B, ?_, ?_⟩
    · intro u
      have hfin : ({v : S | e v < e u} : Set S).Finite :=
        (Set.finite_lt_nat (e u)).preimage he.injOn
      refine Filter.inter_mem (hA u) ((Filter.biInter_mem hfin).2 ?_)
      intro v hv
      exact Ultrafilter.compl_mem_iff_notMem.2 fun hva =>
        (ne_of_lt (show e v < e u from hv)) (congrArg e (hisolated v u hva).symm)
    · have disjoint_of_lt {u v : S} (h : e u < e v) : Disjoint (B u) (B v) := by
        refine Set.disjoint_left.2 ?_
        intro n hnu hnv
        exact (Set.mem_iInter₂.mp hnv.2 u h) hnu.1
      intro u v huv
      rcases lt_or_gt_of_ne (fun h => huv (he h)) with hlt | hgt
      · exact disjoint_of_lt hlt
      · exact (disjoint_of_lt hgt).symm
