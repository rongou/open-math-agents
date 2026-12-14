import OMAStatements.S_mo_179002

open OMA.S_mo_179002
open Set Filter Topology TopologicalSpace
open scoped OnePoint

namespace OMA.P_mo_179002

lemma compact_clopen {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    (h : IsTopologicalBasis {s : Set X | IsClopen s}) {x : X} {U : Set X}
    (hU : U ∈ 𝓝 x) : ∃ K : Set X, IsClopen K ∧ IsCompact K ∧ x ∈ K ∧ K ⊆ U := by
  obtain ⟨C, hn, hs, hc⟩ := local_compact_nhds hU
  obtain ⟨K, hk, hx, hkc⟩ := h.mem_nhds_iff.mp hn
  exact ⟨K, hk, hc.of_isClosed_subset hk.1 hkc, hx, hkc.trans hs⟩

lemma onepoint_second (X : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] [SecondCountableTopology X] :
    SecondCountableTopology (OnePoint X) := by
  let c : X → OnePoint X := (↑)
  let K := CompactExhaustion.choice X
  let B := (fun s : Set X => c '' s) '' countableBasis X
  let C := range (fun n : ℕ => (c '' K n)ᶜ)
  have hcount : (B ∪ C).Countable := ((countable_countableBasis X).image (fun s : Set X => c '' s)).union (countable_range (fun n : ℕ => (c '' K n)ᶜ))
  refine IsTopologicalBasis.secondCountableTopology ?_ hcount
  change IsTopologicalBasis (B ∪ C)
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro s (hs | hs)
    · obtain ⟨t, ht, rfl⟩ := hs
      exact OnePoint.isOpen_image_coe.mpr (isOpen_of_mem_countableBasis ht)
    · obtain ⟨n, rfl⟩ := hs
      exact OnePoint.isOpen_compl_image_coe.mpr ⟨(K.isCompact n).isClosed, K.isCompact n⟩
  · intro x U hx hU
    rcases eq_or_ne x ∞ with rfl | hn
    · have hc := (OnePoint.isOpen_iff_of_mem hx).mp hU
      obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hc.2
      refine ⟨(c '' K n)ᶜ, Or.inr ⟨n, rfl⟩, OnePoint.infty_notMem_image_coe, ?_⟩
      intro y hy
      by_contra hny
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (by aesop : y ≠ ∞)
      exact hy ⟨z, hn hny, rfl⟩
    · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hn
      obtain ⟨t, ht, hz, hsub⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp
        ((hU.preimage OnePoint.continuous_coe).mem_nhds hx)
      exact ⟨c '' t, Or.inl ⟨t, ht, rfl⟩, ⟨z, hz, rfl⟩, image_subset_iff.mpr hsub⟩

lemma onepoint_sep (X : Type*) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    (h : IsTopologicalBasis {s : Set X | IsClopen s}) : TotallySeparatedSpace (OnePoint X) := by
  classical
  have hsep : ∀ (x : X) (y : OnePoint X), (x : OnePoint X) ≠ y →
      ∃ C : Set (OnePoint X), IsClopen C ∧ (x : OnePoint X) ∈ C ∧ y ∉ C := by
    intro x y hxy
    let U := ((↑) : X → OnePoint X) ⁻¹' {y}ᶜ
    have hU : U ∈ 𝓝 x := (isOpen_compl_singleton.preimage OnePoint.continuous_coe).mem_nhds hxy
    obtain ⟨K, hk, hc, hx, hs⟩ := compact_clopen h hU
    exact ⟨(↑) '' K, ⟨OnePoint.isClosed_image_coe.mpr ⟨hk.1, hc⟩,
      OnePoint.isOpen_image_coe.mpr hk.2⟩, ⟨x, hx, rfl⟩, by
        rintro ⟨z, hz, rfl⟩
        exact hs hz rfl⟩
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y hxy
  by_cases hx : x = ∞
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (by aesop : y ≠ ∞)
    obtain ⟨C, hc, hz, hx'⟩ := hsep z x hxy.symm
    exact ⟨Cᶜ, hc.compl, hx', by simpa using hz⟩
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx
    exact hsep z y hxy

lemma sum_lc {L R : Type*} [TopologicalSpace L] [TopologicalSpace R]
    [LocallyCompactSpace L] [LocallyCompactSpace R] : LocallyCompactSpace (L ⊕ R) := by
  constructor
  rintro (x | x) U hU
  · rw [← IsOpenEmbedding.inl.map_nhds_eq] at hU
    obtain ⟨K, hn, hs, hc⟩ := local_compact_nhds (mem_map.mp hU)
    exact ⟨Sum.inl '' K,
      by rw [← IsOpenEmbedding.inl.map_nhds_eq]; exact mem_map.mpr (mem_of_superset hn (fun z hz => ⟨z, hz, rfl⟩)),
      image_subset_iff.mpr hs, hc.image continuous_inl⟩
  · rw [← IsOpenEmbedding.inr.map_nhds_eq] at hU
    obtain ⟨K, hn, hs, hc⟩ := local_compact_nhds (mem_map.mp hU)
    exact ⟨Sum.inr '' K,
      by rw [← IsOpenEmbedding.inr.map_nhds_eq]; exact mem_map.mpr (mem_of_superset hn (fun z hz => ⟨z, hz, rfl⟩)),
      image_subset_iff.mpr hs, hc.image continuous_inr⟩

lemma sum_basis {L R : Type*} [TopologicalSpace L] [TopologicalSpace R]
    (hL : IsTopologicalBasis {s : Set L | IsClopen s})
    (hR : IsTopologicalBasis {s : Set R | IsClopen s}) :
    IsTopologicalBasis {s : Set (L ⊕ R) | IsClopen s} := by
  apply isTopologicalBasis_of_isOpen_of_nhds (fun _ hs => hs.2)
  rintro (x | x) U hx hU
  · obtain ⟨K, hk, hn, hs⟩ := hL.mem_nhds_iff.mp ((hU.preimage continuous_inl).mem_nhds hx)
    exact ⟨Sum.inl '' K, ⟨isClosedMap_inl _ hk.1, isOpenMap_inl _ hk.2⟩,
      ⟨x, hn, rfl⟩, image_subset_iff.mpr hs⟩
  · obtain ⟨K, hk, hn, hs⟩ := hR.mem_nhds_iff.mp ((hU.preimage continuous_inr).mem_nhds hx)
    exact ⟨Sum.inr '' K, ⟨isClosedMap_inr _ hk.1, isOpenMap_inr _ hk.2⟩,
      ⟨x, hn, rfl⟩, image_subset_iff.mpr hs⟩

end OMA.P_mo_179002

open OMA.P_mo_179002

theorem OMA.solution : type_of% @OMA.S_mo_179002.main := by
  classical
  intro X _ _ _ hb A B hAi hAc hBi hBc ha hbb
  let : MetricSpace X := metrizableSpaceMetric X
  let D := A ∪ B
  have hd : ∀ x, ¬ AccPt x (𝓟 D) := by
    intro x
    simpa [D, ← sup_principal, accPt_sup] using And.intro (ha x) (hbb x)
  have hd' : ∀ S ⊆ D, IsClosed S := fun S hs => isClosed_iff_accPt.mpr
    fun x hx => (hd x (hx.mono (principal_mono.mpr hs))).elim
  let V (d : D) := (D \ {d.val})ᶜ
  obtain ⟨W, wo, wc, wf, ws⟩ := precise_refinement_set (hd' D subset_rfl) V
    (fun d => (hd' _ sdiff_subset).isOpen_compl) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, by simp [V]⟩)
  have wmem (d : D) : d.val ∈ W d := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (wc d.property)
    have h : d = i := Subtype.ext (by simpa [V, d.property] using ws i hi)
    simpa [← h] using hi
  choose K kc kk km ks using fun d => compact_clopen hb ((wo d).mem_nhds (wmem d))
  let U := ⋃ d, K d
  have hu : IsClopen U := ⟨(wf.subset ks).isClosed_iUnion fun d => (kc d).1,
    isOpen_iUnion fun d => (kc d).2⟩
  have du : D ⊆ U := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, km ⟨x, hx⟩⟩
  have : Countable D := hAc.union hBc
  have : LocallyCompactSpace U := hu.2.locallyCompactSpace
  have : LocallyCompactSpace (Uᶜ : Set X) := hu.compl.2.locallyCompactSpace
  have : SigmaCompactSpace U := SigmaCompactSpace.of_countable
    (range fun d => ((↑) : U → X) ⁻¹' K d) (countable_range _)
    (by rintro _ ⟨d, rfl⟩; exact hu.1.isClosedEmbedding_subtypeVal.isCompact_preimage (kk d))
    (by ext x; simpa [U] using x.property)
  have : TotallySeparatedSpace X := totallySeparatedSpace_of_t0_of_basis_clopen hb
  have : SecondCountableTopology (OnePoint U) := onepoint_second U
  have : TotallySeparatedSpace (OnePoint U) := onepoint_sep U loc_compact_Haus_tot_disc_of_zero_dim
  let Y := OnePoint U ⊕ (Uᶜ : Set X)
  let : MetricSpace (OnePoint U) := metrizableSpaceMetric _
  let : MetricSpace Y := Metric.metricSpaceSum
  have : LocallyCompactSpace Y := sum_lc
  let F : U ⊕ (Uᶜ : Set X) ≃ X := Equiv.Set.sumCompl U
  have hF : IsEmbedding F := by
    change IsEmbedding (Sum.elim ((↑) : U → X) ((↑) : (Uᶜ : Set X) → X))
    apply IsEmbedding.subtypeVal.sumElim IsEmbedding.subtypeVal
    · rw [Subtype.range_coe, Subtype.range_coe, hu.1.closure_eq]
      exact disjoint_compl_right
    · rw [Subtype.range_coe, Subtype.range_coe, hu.compl.1.closure_eq]
      exact disjoint_compl_right
  let G : U ⊕ (Uᶜ : Set X) → Y := Sum.elim (Sum.inl ∘ ((↑) : U → OnePoint U)) Sum.inr
  have hG : IsEmbedding G := by
    apply (IsEmbedding.inl.comp OnePoint.isOpenEmbedding_coe.1).sumElim IsEmbedding.inr
    · exact isCompl_range_inl_range_inr.disjoint.mono_left
        (closure_minimal (range_comp_subset_range _ _) (isClopen_range_inl).1)
    · rw [isClopen_range_inr.1.closure_eq]
      exact isCompl_range_inl_range_inr.disjoint.mono_left (range_comp_subset_range _ _)
  let e := G ∘ F.symm
  have he : IsEmbedding e := hG.comp (F.toHomeomorphOfIsInducing hF.isInducing).symm.isEmbedding
  let p : Y := Sum.inl ∞
  have hr : (range e)ᶜ = {p} := by
    ext y
    have hRange : range e = range G := by
      change range (G ∘ F.symm) = range G
      rw [range_comp, F.symm.surjective.range_eq, image_univ]
    rw [hRange]
    rcases y with z | z
    · change (Sum.inl z ∉ range G) ↔ Sum.inl z = Sum.inl ∞
      simp only [G, mem_range, Sum.inl.injEq]
      constructor
      · intro h
        by_contra hn
        obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hn
        exact h ⟨Sum.inl x, rfl⟩
      · rintro rfl ⟨x, hx⟩
        cases x <;> simp [Function.comp_def] at hx
    · change (Sum.inr z ∉ range G) ↔ Sum.inr z = Sum.inl ∞
      simp only [reduceCtorEq, iff_false, not_not]
      exact ⟨Sum.inr z, rfl⟩
  refine ⟨Y, inferInstance, e, he, hr ▸ countable_singleton p, hr ▸ singleton_nonempty p,
    ?_, inferInstance, inferInstance, sum_basis isTopologicalBasis_isClopen loc_compact_Haus_tot_disc_of_zero_dim, ?_⟩
  · rw [hr]
    exact fun x hx => Set.Infinite.of_accPt hx (finite_singleton p)
  · rw [hr]
    intro y hy
    rw [mem_singleton_iff.mp hy]
    have hacc (S : Set X) (hS : S.Infinite) (hSu : S ⊆ U) (hSacc : ∀ x, ¬ AccPt x (𝓟 S)) :
        AccPt p (𝓟 (e '' S)) := by
      have hinf : (((↑) : U → X) ⁻¹' S).Infinite := by
        exact hS.preimage (by rw [Subtype.range_coe]; exact hSu)
      have h : (((↑) : U → OnePoint U) '' (((↑) : U → X) ⁻¹' S)).Infinite :=
        hinf.image OnePoint.coe_injective.injOn
      obtain ⟨z, hz⟩ := h.exists_accPt_principal
      have hz' : z = ∞ := by
        by_contra hn
        obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hn
        have h1 := OnePoint.isOpenEmbedding_coe.isOpenMap.accPt_comap hz
        rw [comap_principal, preimage_image_eq _ OnePoint.coe_injective] at h1
        have h2 := h1.map continuous_subtype_val.continuousAt Subtype.val_injective
        rw [map_principal] at h2
        exact hSacc x (h2.mono (principal_mono.mpr (image_preimage_subset _ _)))
      rw [hz'] at hz
      have h3 := hz.map (f := (Sum.inl : OnePoint U → Y)) continuous_inl.continuousAt Sum.inl_injective
      rw [map_principal] at h3
      apply h3.mono
      apply principal_mono.mpr
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simp [e, F, G]⟩
    exact ⟨hacc A hAi (subset_union_left.trans du) ha, hacc B hBi (subset_union_right.trans du) hbb⟩
