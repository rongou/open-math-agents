import OMAStatements.S_mo_475934

open Set Filter Topology TopologicalSpace Function
open OMA.S_mo_475934

namespace OMA.Aux475934

lemma ratPointKC : IsKC (OnePoint ℚ) := by
  intro K hK
  let e : ℚ → OnePoint ℚ := OnePoint.some
  have he : IsEmbedding e := OnePoint.isOpenEmbedding_coe.isEmbedding
  have hclosed : IsClosed (e ⁻¹' K) := by
    apply (CompactlyCoherentSpace.isClosed_iff _).2
    intro B hB
    have hBe : IsClosed (e '' B) := OnePoint.isClosed_image_coe.2 ⟨hB.isClosed, hB⟩
    have hC : IsCompact (e '' (B ∩ e ⁻¹' K)) := by
      rw [image_inter_preimage, inter_comm]
      exact hK.inter_right hBe
    have hD := (he.isCompact_iff).2 hC
    have hE := hD.isClosed.preimage (continuous_subtype_val (p := (· ∈ B)))
    simpa only [preimage_inter, Subtype.coe_preimage_self, univ_inter] using hE
  by_cases hi : OnePoint.infty ∈ K
  · exact (OnePoint.isClosed_iff_of_mem hi).2 hclosed
  · apply (OnePoint.isClosed_iff_of_notMem hi).2
    refine ⟨hclosed, he.isCompact_iff.2 ?_⟩
    have : e '' (e ⁻¹' K) = K := by
      apply image_preimage_eq_iff.mpr
      rw [show range e = {OnePoint.infty}ᶜ from OnePoint.compl_infty.symm]
      exact fun x hx heq => hi ((mem_singleton_iff.mp heq) ▸ hx)
    rwa [this]

lemma ratPointNotT2 : ¬ T2Space (OnePoint ℚ) := by
  intro h
  letI := h
  obtain ⟨U, V, hU, hV, hu, hv, hUV⟩ := t2_separation (OnePoint.coe_ne_infty (0 : ℚ))
  let e : ℚ → OnePoint ℚ := OnePoint.some
  let C := (e ⁻¹' V)ᶜ
  have hc : IsCompact C := (OnePoint.isOpen_iff_of_mem hv).1 hV |>.2
  have hu' : (0 : ℚ) ∈ e ⁻¹' U := hu
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
    ((hU.preimage OnePoint.continuous_coe).mem_nhds hu')
  have hball : Metric.ball (0 : ℚ) δ ⊆ C := fun q hq hqv =>
    disjoint_left.1 hUV (hsub hq) hqv
  obtain ⟨r, hr, hr0, hrδ⟩ := exists_irrational_btwn hδ
  have hrb : r ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Real.dist_eq, abs_of_pos hr0] using hrδ
  let S := ((↑) : ℚ → ℝ) '' C
  have hS : IsClosed S := (hc.image Rat.continuous_coe_real).isClosed
  have hm : r ∈ S := by
    rw [← hS.closure_eq]
    apply mem_closure_iff.2
    intro W hW hrW
    have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hd.exists_mem_open
      (hW.inter Metric.isOpen_ball) ⟨r, hrW, hrb⟩
    have hq' : dist (q : ℝ) ((0 : ℚ) : ℝ) < δ := by simpa using hq.2
    exact ⟨q, hq.1, q, hball (show dist q 0 < δ by simpa only [Rat.dist_cast] using hq'), rfl⟩
  exact hr (show r ∈ range ((↑) : ℚ → ℝ) from image_subset_range _ _ hm)

lemma meetDirected {X J : Type*} [TopologicalSpace X] [Nonempty J]
    {K : Set X} (hK : IsCompact K) (F : J → Set X)
    (hD : Directed (· ⊇ ·) F) (hC : ∀ j, IsClosed (F j))
    (hN : ∀ j, (K ∩ F j).Nonempty) : (K ∩ ⋂ j, F j).Nonempty := by
  by_contra h
  obtain ⟨j, hj⟩ := hK.elim_directed_family_closed F hC (not_nonempty_iff_eq_empty.mp h) hD
  exact (hN j).ne_empty hj

lemma piCompactInter {X I J : Type*} [TopologicalSpace X] [T1Space X]
    [Nonempty J] (hKC : IsKC X) (K : J → Set (I → X))
    (hD : Directed (· ⊇ ·) K) (hC : ∀ j, IsCompact (K j)) (hN : ∀ j, (K j).Nonempty) :
    (⋂ j, K j).Nonempty := by
  classical
  let C : Set (I × X) → Set (I → X) := fun s => {f | ∀ p ∈ s, f p.1 = p.2}
  have hanti : ∀ {s t}, s ⊆ t → C t ⊆ C s := fun h _ hf p hp => hf p (h hp)
  have hclosed : ∀ s, IsClosed (C s) := by
    intro s
    have he : C s = ⋂ p ∈ s, (fun f : I → X => f p.1) ⁻¹' {p.2} := by
      ext f
      simp [C]
    rw [he]
    exact isClosed_biInter fun p _ => isClosed_singleton.preimage (continuous_apply p.1)
  let P : Set (Set (I × X)) := {s | ∀ j, (K j ∩ C s).Nonempty}
  have hEmpty : ∅ ∈ P := by
    intro j
    obtain ⟨x, hx⟩ := hN j
    exact ⟨x, hx, by simp [C]⟩
  obtain ⟨s, hs, hmax⟩ := zorn_subset P (fun c hc hchain => by
    by_cases hn : c.Nonempty
    · letI : Nonempty c := hn.to_subtype
      have hd : Directed (· ⊇ ·) (fun a : c => C a.val) := by
        intro a b
        rcases hchain.total a.property b.property with hab | hba
        · exact ⟨b, hanti hab, Subset.rfl⟩
        · exact ⟨a, Subset.rfl, hanti hba⟩
      refine ⟨⋃₀ c, ?_, fun a ha => subset_sUnion_of_mem ha⟩
      intro j
      obtain ⟨f, hf, hfc⟩ := meetDirected (hC j) (fun a : c => C a.val) hd
        (fun a => hclosed a.val) (fun a => hc a.property j)
      refine ⟨f, hf, ?_⟩
      intro p hp
      obtain ⟨a, ha, hpa⟩ := mem_sUnion.1 hp
      exact (mem_iInter.1 hfc ⟨a, ha⟩) p hpa
    · refine ⟨∅, hEmpty, ?_⟩
      intro a ha
      exact (hn ⟨a, ha⟩).elim)
  have hfull : ∀ i, ∃ v, (i, v) ∈ s := by
    intro i
    let F : J → Set X := fun j => (fun f : I → X => f i) '' (K j ∩ C s)
    have hFc : ∀ j, IsCompact (F j) := fun j => ((hC j).inter_right (hclosed s)).image (continuous_apply i)
    have hFd : Directed (· ⊇ ·) F := by
      intro j k
      obtain ⟨l, hlj, hlk⟩ := hD j k
      exact ⟨l, image_mono (inter_subset_inter_left _ hlj), image_mono (inter_subset_inter_left _ hlk)⟩
    obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hFd
      (fun j => (hs j).image _) hFc (fun j => hKC _ (hFc j))
    have hin : insert (i, v) s ∈ P := by
      intro j
      obtain ⟨f, ⟨hf, hfs⟩, rfl⟩ := mem_iInter.1 hv j
      refine ⟨f, hf, ?_⟩
      intro p hp
      rcases mem_insert_iff.1 hp with rfl | hp
      · rfl
      · exact hfs p hp
    exact ⟨v, hmax hin (subset_insert _ _) (mem_insert _ _)⟩
  choose f hf using hfull
  refine ⟨f, mem_iInter.2 fun j => ?_⟩
  obtain ⟨g, hg, hgs⟩ := hs j
  have he : g = f := funext fun i => hgs (i, f i) (hf i)
  exact he ▸ hg

lemma finerKC {Y : Type*} [t : TopologicalSpace Y] [CompactSpace Y]
    (hF : ∀ (F : Set (Set Y)), F.Nonempty → DirectedOn (· ⊇ ·) F →
      (∀ K ∈ F, IsCompact K ∧ K.Nonempty) → (⋂₀ F).Nonempty) :
    ∃ v : TopologicalSpace Y, v ≤ t ∧ @CompactSpace Y v ∧ @IsKC Y v := by
  classical
  let P : Set (Set (Set Y)) := {S | (∀ K, IsClosed K → K ∈ S) ∧
    (∀ K ∈ S, IsCompact K) ∧ (∀ A ∈ S, ∀ B ∈ S, A ∩ B ∈ S)}
  let S₀ : Set (Set Y) := {K | IsClosed K}
  have hS₀ : S₀ ∈ P := ⟨fun _ h => h, fun _ h => IsClosed.isCompact h,
    fun _ hA _ hB => IsClosed.inter hA hB⟩
  obtain ⟨S, hS, hmax⟩ := zorn_subset P (fun c hc hchain => by
    rcases c.eq_empty_or_nonempty with rfl | ⟨T, hT⟩
    · exact ⟨S₀, hS₀, by simp⟩
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun A hA => subset_sUnion_of_mem hA⟩
    · exact fun K hK => mem_sUnion.2 ⟨T, hT, (hc hT).1 K hK⟩
    · rintro K ⟨A, hA, hK⟩
      exact (hc hA).2.1 K hK
    · rintro A ⟨U, hU, hAU⟩ B ⟨V, hV, hBV⟩
      rcases hchain.total hU hV with h | h
      · exact ⟨V, hV, (hc hV).2.2 A (h hAU) B hBV⟩
      · exact ⟨U, hU, (hc hU).2.2 A hAU B (h hBV)⟩)
  have hSorig : ∀ K, @IsClosed Y t K → K ∈ S := hS.1
  have hsuniv : (univ : Set Y) ∈ S := hSorig _ isClosed_univ
  let v := generateFrom {K : Set Y | Kᶜ ∈ S}
  have hv : v ≤ t := by
    intro K hK
    exact GenerateOpen.basic K (hSorig _ (@IsOpen.isClosed_compl Y t K hK))
  have hc : @CompactSpace Y v := by
    apply @compactSpace_generateFrom Y v _ rfl
    intro V hV hcover
    by_contra! h
    let g : Finset V → Set Y := fun L => ⋂ i ∈ L, (i.val : Set Y)ᶜ
    have hg : ∀ L, g L ∈ S := by
      intro L
      induction L using Finset.induction_on with
      | empty => simpa [g] using hsuniv
      | insert i L hi ih =>
        change (⋂ j ∈ insert i L, (j.val : Set Y)ᶜ) ∈ S
        rw [Finset.set_biInter_insert]
        exact hS.2.2 i.valᶜ (hV i.property) (g L) ih
    have hn : ∀ L, (g L).Nonempty := by
      intro L
      by_contra hL
      have hV' : ⋃₀ (Subtype.val '' (L : Set V)) = (univ : Set Y) := by
        apply eq_univ_of_forall
        intro y
        by_contra hy
        apply hL
        refine ⟨y, ?_⟩
        simp only [g, mem_iInter, mem_compl_iff]
        exact fun i hi hiy => hy (mem_sUnion.2 ⟨i.val, ⟨i, hi, rfl⟩, hiy⟩)
      exact h _ (by simp) (L.finite_toSet.image _) hV'
    obtain ⟨y, hy⟩ := hF (range g) (range_nonempty g) (by
      rintro _ ⟨L, rfl⟩ _ ⟨M, rfl⟩
      refine ⟨g (L ∪ M), mem_range_self _, ?_, ?_⟩
      · exact biInter_subset_biInter_left Finset.subset_union_left
      · exact biInter_subset_biInter_left Finset.subset_union_right)
      (by rintro _ ⟨L, rfl⟩; exact ⟨hS.2.1 _ (hg L), hn L⟩)
    have hyV : y ∈ ⋃₀ V := hcover.symm ▸ mem_univ y
    obtain ⟨W, hW, hyW⟩ := mem_sUnion.1 hyV
    let i : V := ⟨W, hW⟩
    have hy' : y ∈ g {i} := mem_sInter.1 hy (g {i}) (mem_range_self _)
    exact (mem_iInter.1 (mem_iInter.1 hy' i) (Finset.mem_singleton_self i)) hyW
  have hclosed : ∀ K ∈ S, @IsClosed Y v K := by
    intro K hK
    exact ⟨GenerateOpen.basic _ (by simpa)⟩
  refine ⟨v, hv, hc, ?_⟩
  intro K hK
  let C : Set (Set Y) := {L | ∃ A B, @IsClosed Y v A ∧ @IsClosed Y v B ∧ L = A ∪ (B ∩ K)}
  have hCu : ∀ A, @IsClosed Y v A → A ∈ C := fun A hA =>
    ⟨A, ∅, hA, @isClosed_empty Y v, by simp⟩
  have hid : @Continuous Y Y v t id := continuous_id_of_le hv
  have hC : C ∈ P := by
    refine ⟨fun A hA => hCu A (@IsClosed.preimage Y Y v t id hid A hA), ?_, ?_⟩
    · rintro L ⟨A, B, hA, hB, rfl⟩
      have h' : @IsCompact Y v (A ∪ (B ∩ K)) := by
        letI := v
        letI : CompactSpace Y := hc
        exact hA.isCompact.union (hK.inter_left hB)
      simpa using @IsCompact.image Y Y v t _ _ h' hid
    · rintro L ⟨A, B, hA, hB, rfl⟩ M ⟨D, E, hD, hE, rfl⟩
      refine ⟨A ∩ D, (A ∩ E) ∪ (B ∩ D) ∪ (B ∩ E), hA.inter hD,
        ((hA.inter hE).union (hB.inter hD)).union (hB.inter hE), ?_⟩
      ext x
      simp only [mem_inter_iff, mem_union]
      tauto
  exact hclosed K (hmax hC (fun L hL => hCu L (hclosed L hL))
    ⟨∅, univ, @isClosed_empty Y v, @isClosed_univ Y v, by simp⟩)

lemma hausdorffImage {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (hX : IsKC X)
    {f : Y → X} (hf : Continuous f) (hs : Surjective f) : T2Space X := by
  have hc : IsClosedMap f := fun S hS => hX _ (hS.isCompact.image hf)
  constructor
  intro a b hab
  have hd : Disjoint (f ⁻¹' ({a} : Set X)) (f ⁻¹' ({b} : Set X)) :=
    (disjoint_singleton.2 hab).preimage f
  obtain ⟨U, V, hU, hV, ha, hb, huv⟩ := normal_separation
    (isClosed_singleton.preimage hf) (isClosed_singleton.preimage hf) hd
  refine ⟨(f '' Uᶜ)ᶜ, (f '' Vᶜ)ᶜ, (hc _ hU.isClosed_compl).isOpen_compl,
    (hc _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy (ha (by simp))
  · rintro ⟨y, hy, rfl⟩
    exact hy (hb (by simp))
  · rw [disjoint_left]
    intro x hx hy
    obtain ⟨y, rfl⟩ := hs x
    have hyU : y ∈ U := by
      by_contra h
      exact hx ⟨y, h, rfl⟩
    have hyV : y ∈ V := by
      by_contra h
      exact hy ⟨y, h, rfl⟩
    exact disjoint_left.1 huv hyU hyV

lemma nonKThree {X : Type*} [t : TopologicalSpace X] [T1Space X] [Countable X]
    (a b : X) (hab : a ≠ b) (hKC : IsKC X) (hT2 : ¬ T2Space X)
    {v : TopologicalSpace ((ℕ → X) → X)}
    (hv : v ≤ @Pi.topologicalSpace (ℕ → X) (fun _ => X) (fun _ => t))
    (hcc : @CompactSpace ((ℕ → X) → X) v) (hKCu : @IsKC ((ℕ → X) → X) v) :
    ¬ @IsK3Space ((ℕ → X) → X) v := by
  classical
  let Y := (ℕ → X) → X
  have hid : @Continuous Y Y v (@Pi.topologicalSpace (ℕ → X) (fun _ => X) (fun _ => t)) id :=
    continuous_id_of_le hv
  have hproj (f : ℕ → X) : @Continuous Y X v t (fun y : Y => y f) :=
    @Continuous.comp Y Y X v Pi.topologicalSpace t _ _ (continuous_apply f) hid
  letI : TopologicalSpace Y := v
  letI : CompactSpace Y := hcc
  let E : ℕ → Y := fun n f => f n
  let A := range E
  let test (n : ℕ) (i : ℕ) := if i = n then a else b
  have htest (i n : ℕ) : E i (test n) ≠ b ↔ i = n := by
    by_cases h : i = n <;> simp [E, test, h, hab]
  have hA : ¬ IsClosed A := by
    intro h
    have hcover : A ⊆ ⋃ n, (fun y : Y => y (test n)) ⁻¹' ({b} : Set X)ᶜ := by
      rintro _ ⟨n, rfl⟩
      exact mem_iUnion.2 ⟨n, (htest n n).2 rfl⟩
    obtain ⟨J, hJ⟩ := h.isCompact.elim_finite_subcover _
      (fun n => isClosed_singleton.isOpen_compl.preimage (hproj (test n))) hcover
    obtain ⟨n, hn⟩ := J.exists_notMem
    have hy := hJ (mem_range_self (f := E) n)
    simp only [mem_iUnion, mem_preimage, mem_compl_iff, mem_singleton_iff] at hy
    obtain ⟨j, hj, hh⟩ := hy
    exact hn ((htest n j).1 hh ▸ hj)
  intro h
  apply hA
  apply h A
  intro K hK hk
  let B : Set ℕ := E ⁻¹' K
  have hB : B.Finite := by
    by_contra hBi
    have hBi : B.Infinite := hBi
    let e := hBi.natEmbedding B
    let g : ℕ → ℕ := fun n => (e n).val
    have hg : Injective g := Subtype.val_injective.comp e.injective
    letI : Nonempty X := ⟨a⟩
    obtain ⟨r, hr⟩ := exists_surjective_nat X
    let f : ℕ → X := r ∘ invFun g
    have hfg (n : ℕ) : f (g n) = r n := congrArg r (leftInverse_invFun hg n)
    let φ : K → X := fun x => x.val f
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    letI : T2Space K := hk
    have hs : Surjective φ := by
      intro x
      obtain ⟨n, rfl⟩ := hr x
      exact ⟨⟨E (g n), (e n).property⟩, hfg n⟩
    exact hT2 (hausdorffImage hKC ((hproj f).comp continuous_subtype_val) hs)
  have hEq : (Subtype.val : K → Y) ⁻¹' A = (Subtype.val : K → Y) ⁻¹' (E '' B) := by
    ext x
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_, hn⟩
      change E n ∈ K
      rw [hn]
      exact x.property
    · rintro ⟨n, _, hn⟩
      exact ⟨n, hn⟩
  rw [hEq]
  exact (hKCu _ (hB.image E).isCompact).preimage continuous_subtype_val

lemma compactKC_K1 {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (hKC : IsKC Y) :
    IsK1Space Y := by
  intro A hA
  let U : Set Y := univ
  let e : ↥U → Y := Subtype.val
  have hU : IsCompact U := isCompact_univ
  letI : CompactSpace ↥U := isCompact_iff_compactSpace.mp hU
  have h : IsCompact (e '' (e ⁻¹' A)) :=
    (hA U hU).isCompact.image continuous_subtype_val
  have he : e '' (e ⁻¹' A) = A := by
    apply image_preimage_eq_iff.mpr
    exact fun y _ => ⟨⟨y, mem_univ y⟩, rfl⟩
  exact hKC A (he ▸ h)

end OMA.Aux475934

open OMA.Aux475934

theorem OMA.solution : type_of% @OMA.S_mo_475934.main := by
  let X := OnePoint ℚ
  letI : Countable X := (inferInstance : Countable (Option ℚ))
  let Y := (ℕ → X) → X
  obtain ⟨v, hv, hc, hkc⟩ := @finerKC Y Pi.topologicalSpace inferInstance (fun F hN hD hC => by
    letI : Nonempty F := hN.to_subtype
    rw [sInter_eq_iInter]
    exact piCompactInter ratPointKC (fun K : F => K.val) hD.directed_val
      (fun K => (hC _ K.property).1) (fun K => (hC _ K.property).2))
  refine ⟨Y, v, @compactKC_K1 Y v hc hkc, hkc, ?_⟩
  exact nonKThree (OnePoint.some (0 : ℚ)) OnePoint.infty (OnePoint.coe_ne_infty _) ratPointKC ratPointNotT2 hv hc hkc