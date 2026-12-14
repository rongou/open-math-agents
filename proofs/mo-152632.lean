import OMAStatements.S_mo_152632

open Classical in
private lemma biUnion_isClopen {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (S : ι → Set X) (hS : ∀ i, IsClopen (S i)) :
    IsClopen (⋃ i ∈ s, S i) := by
  induction s using Finset.induction_on with
  | empty => simp [isClopen_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (hS a).union ih

open Classical in
private lemma map_biUnion_finset {X G : Type*} [TopologicalSpace X] [CommSemiring G]
    (μ : OMA.S_mo_152632.ClopenMeasure X G) {ι : Type*}
    (s : Finset ι) (S : ι → Set X) (hS : ∀ i, IsClopen (S i))
    (hdisj : Pairwise (fun i j => Disjoint (S i) (S j))) :
    μ.toFun (⋃ i ∈ s, S i) = ∑ i ∈ s, μ.toFun (S i) := by
  induction s using Finset.induction_on with
  | empty => simp [μ.map_empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdj : Disjoint (S a) (⋃ i ∈ s, S i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (fun h => ha (h ▸ hi))
    rw [μ.map_union (S a) (⋃ i ∈ s, S i) (hS a) (biUnion_isClopen s S hS) hdj, ih]

theorem OMA.solution : type_of% @OMA.S_mo_152632.main := by
  classical
  intro X G _ _ _ _ _ _ μ f hf
  -- Since G is compact and discrete, it is finite.
  have hcover : (Set.univ : Set G) ⊆ ⋃ g : G, ({g} : Set G) := by
    intro g _
    exact Set.mem_iUnion.mpr ⟨g, rfl⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun g : G => ({g} : Set G))
    (fun g => isOpen_discrete _) hcover
  let _ : Fintype G := ⟨s, fun g => by
    have hg := hs (Set.mem_univ g)
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    exact hg'⟩
  let e : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  -- Build the clopen partition of X into fibers of f.
  let C : OMA.S_mo_152632.ClopenPartition X :=
    { n := Fintype.card G
      sets := fun i => f ⁻¹' {e i}
      isClopen := fun i => (isClopen_discrete {e i}).preimage hf
      pairwiseDisjoint := by
        intro i j hij
        rw [Set.disjoint_left]
        intro x hxi hxj
        have h1 : f x = e i := hxi
        have h2 : f x = e j := hxj
        exact hij (e.injective (h1.symm.trans h2))
      iUnion_eq_univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        exact ⟨e.symm (f x), (e.apply_symm_apply (f x)).symm⟩ }
  refine ⟨∑ i : Fin C.n, μ.toFun (C.sets i) * e i, ?_⟩
  intro U hU
  refine ⟨C, ?_⟩
  intro D hDC x hx
  suffices hsum : (∑ j : Fin D.n, μ.toFun (D.sets j) * f (x j)) =
      ∑ i : Fin C.n, μ.toFun (C.sets i) * e i by
    rw [hsum]
    exact mem_of_mem_nhds hU
  let φ : Fin D.n → Fin C.n := fun j => e.symm (f (x j))
  have hsub : ∀ j : Fin D.n, D.sets j ⊆ C.sets (φ j) := by
    intro j
    obtain ⟨i, hi⟩ := hDC j
    have hfx : f (x j) = e i := hi (hx j)
    have hφ : φ j = i := by
      dsimp [φ]
      rw [hfx, e.symm_apply_apply]
    rw [hφ]
    exact hi
  have hCi : ∀ i : Fin C.n,
      C.sets i = ⋃ j ∈ Finset.univ.filter (fun j : Fin D.n => φ j = i), D.sets j := by
    intro i
    ext y
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hy
      have hyu : y ∈ ⋃ j, D.sets j := by rw [D.iUnion_eq_univ]; trivial
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyu
      refine ⟨j, ?_, hj⟩
      have hyφ : y ∈ C.sets (φ j) := hsub j hj
      by_contra hne
      exact Set.disjoint_left.mp (C.pairwiseDisjoint hne) hyφ hy
    · rintro ⟨j, rfl, hj⟩
      exact hsub j hj
  calc
    (∑ j : Fin D.n, μ.toFun (D.sets j) * f (x j))
        = ∑ j : Fin D.n, μ.toFun (D.sets j) * e (φ j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [e.apply_symm_apply]
    _ = ∑ i : Fin C.n, ∑ j ∈ Finset.univ.filter (fun j : Fin D.n => φ j = i),
          μ.toFun (D.sets j) * e (φ j) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (fun _ _ => Finset.mem_univ _)]
    _ = ∑ i : Fin C.n, ∑ j ∈ Finset.univ.filter (fun j : Fin D.n => φ j = i),
          μ.toFun (D.sets j) * e i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
          rw [(Finset.mem_filter.mp hj).2]
    _ = ∑ i : Fin C.n, (∑ j ∈ Finset.univ.filter (fun j : Fin D.n => φ j = i),
          μ.toFun (D.sets j)) * e i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
    _ = ∑ i : Fin C.n, μ.toFun (C.sets i) * e i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hCi i, map_biUnion_finset μ _ D.sets D.isClopen D.pairwiseDisjoint]
