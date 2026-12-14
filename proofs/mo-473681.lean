import OMAStatements.S_mo_473681

open Set Topology Filter

open OMA.S_mo_473681

-- Compact subsets of the one-point compactification of a Hausdorff k-space are closed.
private theorem compactClosedOnePoint {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactlyGeneratedSpace X] {K : Set (OnePoint X)} (hK : IsCompact K) : IsClosed K := by
  let c : X → OnePoint X := (↑)
  have he : IsEmbedding c := OnePoint.isOpenEmbedding_coe.isEmbedding
  by_cases hinf : OnePoint.infty ∈ K
  · apply (OnePoint.isClosed_iff_of_mem hinf).2
    apply (CompactlyGeneratedSpace.isClosed_iff_of_t2 (c ⁻¹' K)).2
    intro L hL
    have hc := (he.isInducing.isCompact_preimage'
      (hK.inter_right (OnePoint.isClosed_image_coe.2 ⟨hL.isClosed, hL⟩))
      (fun _ h => image_subset_range _ _ h.2)).isClosed
    rwa [preimage_inter, preimage_image_eq _ he.injective] at hc
  · have hr : K ⊆ range c := fun y hy => by
      by_contra h
      rw [OnePoint.notMem_range_coe_iff.mp h] at hy
      exact hinf hy
    have hc := he.isInducing.isCompact_preimage' hK hr
    exact (OnePoint.isClosed_iff_of_notMem hinf).2 ⟨hc.isClosed, hc⟩

-- In Baire space every neighbourhood of zero projects onto all naturals in some coordinate.
private theorem noCompactNeighbourhood {K : Set (ℕ → ℕ)}
    (hK : IsCompact K) (hN : K ∈ 𝓝 (fun _ => 0)) : False := by
  obtain ⟨U, hUK, hU, h0⟩ := mem_nhds_iff.mp hN
  obtain ⟨I, V, hV, hVU⟩ := isOpen_pi_iff.mp hU _ h0
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset I
  have hfull : (fun f : ℕ → ℕ => f i) '' K = univ := by
    refine eq_univ_of_forall fun n => ⟨(fun j => if j = i then n else 0), ?_, by simp⟩
    refine hUK (hVU ?_)
    intro j hj
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simpa [hji] using (hV j hj).2
  have hfinite := (hK.image (continuous_apply i)).finite_of_discrete
  rw [hfull] at hfinite
  exact Set.infinite_univ hfinite

private theorem baireOnePointNotSeparated (U V : Set (OnePoint (ℕ → ℕ)))
    (hU : IsOpen U) (hV : IsOpen V)
    (hx : ((fun _ : ℕ => 0) : OnePoint (ℕ → ℕ)) ∈ U)
    (hinf : OnePoint.infty ∈ V) (hUV : Disjoint U V) : False := by
  have hK : IsCompact (OnePoint.some ⁻¹' V)ᶜ := ((OnePoint.isOpen_iff_of_mem hinf).mp hV).2
  apply noCompactNeighbourhood hK
  exact Filter.mem_of_superset ((hU.preimage OnePoint.continuous_coe).mem_nhds hx)
    fun _ hu hv => Set.disjoint_left.mp hUV hu hv

-- Every compact-open neighbourhood of a map to the Sierpiński space only
-- requires the map to be true on some compact subset of its truth set.
private theorem sierpinskiNeighbourhood {X : Type} [TopologicalSpace X]
    {f : C(X, Prop)} {N : Set C(X, Prop)} (hN : N ∈ 𝓝 f) :
    ∃ K : Set X, IsCompact K ∧ (∀ x ∈ K, f x) ∧
      ∀ g : C(X, Prop), (∀ x ∈ K, g x) → g ∈ N := by
  obtain ⟨S, hSf, hS, hSN⟩ := ContinuousMap.mem_nhds_iff.mp hN
  let R := {CW ∈ S | False ∉ CW.2}
  have hRf : R.Finite := hSf.subset fun _ h => h.1
  let K : Set X := ⋃ CW ∈ R, CW.1
  have hK : IsCompact K :=
    hRf.isCompact_biUnion fun CW hCW => (hS CW.1 CW.2 hCW.1).1
  refine ⟨K, hK, ?_, ?_⟩
  · intro x hx
    rcases mem_iUnion₂.mp hx with ⟨CW, hCW, hxC⟩
    by_contra hn
    exact hCW.2 ((propext ⟨hn, False.elim⟩) ▸ (hS CW.1 CW.2 hCW.1).2.2 hxC)
  · intro g hg
    apply hSN
    intro C W hCW x hxC
    obtain ⟨_, hWo, hf⟩ := hS C W hCW
    by_cases hW : False ∈ W
    · have ht : W ∈ (⊤ : Filter Prop) := nhds_false ▸ hWo.mem_nhds hW
      exact Filter.mem_top_iff_forall.mp ht _
    · have hxK : x ∈ K := mem_iUnion₂.mpr ⟨(C, W), ⟨hCW, hW⟩, hxC⟩
      have hfx : f x := by
        by_contra hn
        exact hW ((propext ⟨hn, False.elim⟩) ▸ hf hxC)
      exact (propext ⟨fun _ => hg x hxK, fun _ => hfx⟩) ▸ hf hxC

private theorem splitNotOpen :
    ¬ IsOpenMap (split (X := OnePoint (ℕ → ℕ)) (Y := Prop) (Z := Prop)) := by
  intro hopen
  let D := OnePoint (ℕ → ℕ)
  let inf : D := OnePoint.infty
  let zero : D := ↑(0 : ℕ → ℕ)
  have hne : zero ≠ inf := OnePoint.coe_ne_infty _
  let f : C(D, Prop) := ⟨fun x => x ≠ inf, continuous_Prop.mpr isOpen_compl_singleton⟩
  let g : C(D, Prop) := ⟨fun x => x ≠ zero, continuous_Prop.mpr isOpen_compl_singleton⟩
  let W : Set (Prop × Prop) := {p | p.1 ∨ p.2}
  have hW : IsOpen W := by
    rw [show W = Prod.fst ⁻¹' {True} ∪ Prod.snd ⁻¹' {True} by ext p; simp [W]]
    exact (isOpen_singleton_true.preimage continuous_fst).union
      (isOpen_singleton_true.preimage continuous_snd)
  let T : Set C(D, Prop × Prop) := {h | MapsTo h univ W}
  have hT : IsOpen T := ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hW
  have hfg : (f, g) ∈ split '' T := by
    refine ⟨f.prodMk g, ?_, rfl⟩
    intro x _
    by_cases h : x = inf <;> simp [f, g, W, h, Ne.symm hne]
  have hN := (hopen _ hT).mem_nhds hfg
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hN
  obtain ⟨A, hA, B, hB, hAB⟩ := hN
  obtain ⟨K, hK, hfK, hKA⟩ := sierpinskiNeighbourhood hA
  obtain ⟨L, hL, hgL, hLB⟩ := sierpinskiNeighbourhood hB
  have hw : ∃ w : D, w ∉ K ∧ w ∉ L := by
    by_contra! hall
    exact baireOnePointNotSeparated _ _ (compactClosedOnePoint hL).isOpen_compl
      (compactClosedOnePoint hK).isOpen_compl
      (fun hx => hgL zero hx rfl) (fun hx => hfK inf hx rfl)
      (Set.disjoint_left.mpr fun x hxL hxK => hxL (hall x hxK))
  obtain ⟨w, hwK, hwL⟩ := hw
  let r : C(D, Prop) := ⟨fun x => x ≠ w, continuous_Prop.mpr isOpen_compl_singleton⟩
  have hrA := hKA r (fun x hx h => hwK (h ▸ hx))
  have hrB := hLB r (fun x hx h => hwL (h ▸ hx))
  obtain ⟨h, hhT, hh⟩ := hAB (mk_mem_prod hrA hrB)
  have hcover : (split h).1 w ∨ (split h).2 w := hhT (mem_univ w)
  rw [hh] at hcover
  exact hcover.elim (fun h => h rfl) (fun h => h rfl)

theorem OMA.solution : type_of% @OMA.S_mo_473681.main := by
  constructor
  · intro X Y Z _ _ _
    exact (ContinuousMap.continuous_postcomp ContinuousMap.fst).prodMk
      (ContinuousMap.continuous_postcomp ContinuousMap.snd)
  · intro h
    exact splitNotOpen (h _ _ _ _ _ _)
