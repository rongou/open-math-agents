import OMAStatements.S_mo_442036

open OMA.S_mo_442036
open Set
open scoped Manifold ContDiff

namespace OMA.P_mo_442036

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MetricSpace M] [ChartedSpace E M]

lemma hull_mono_open {U W K : Set M} (h : W ⊆ U) :
    HolomorphicHull (E := E) W K ⊆ HolomorphicHull (E := E) U K := by
  intro x hx
  exact ⟨h hx.1, fun f hf b hb => hx.2 f (hf.mono h) b hb⟩

lemma stein_shrink {U W : Set M} (hU : IsSteinOpen (E := E) U)
    (hW : IsOpen W) (hWU : W ⊆ U)
    (hc : ∀ K ⊆ W, IsCompact K →
      closure (HolomorphicHull (E := E) W K) ⊆ W) :
    IsSteinOpen (E := E) W := by
  refine ⟨hW, ?_, ?_, ?_⟩
  · intro K hK hk
    have H := (hU.2.1 K (hK.trans hWU) hk).1
    exact ⟨H.of_isClosed_subset isClosed_closure (closure_mono (hull_mono_open hWU)),
      hc K hK hk⟩
  · intro x hx y hy hxy
    obtain ⟨f, hf, hne⟩ := hU.2.2.1 x (hWU hx) y (hWU hy) hxy
    exact ⟨f, hf.mono hWU, hne⟩
  · intro x hx
    obtain ⟨g, e, hg, he, he'x, heq⟩ := hU.2.2.2 x (hWU hx)
    exact ⟨g, e, hg.mono hWU, he, he'x,
      fun _ hy => heq ⟨hy.1, hWU hy.2⟩⟩

lemma stein_inter {U V : Set M} (hU : IsSteinOpen (E := E) U)
    (hV : IsSteinOpen (E := E) V) : IsSteinOpen (E := E) (U ∩ V) := by
  apply stein_shrink hU (hU.1.inter hV.1) inter_subset_left
  intro K hK hk x hx
  exact ⟨(hU.2.1 K (hK.trans inter_subset_left) hk).2
      (closure_mono (hull_mono_open inter_subset_left) hx),
    (hV.2.1 K (hK.trans inter_subset_right) hk).2
      (closure_mono (hull_mono_open inter_subset_right) hx)⟩

lemma stein_finset {ι : Type*} (F : ι → Set M) (s : Finset ι)
    (hu : IsSteinOpen (E := E) (univ : Set M))
    (hf : ∀ i, IsSteinOpen (E := E) (F i)) :
    IsSteinOpen (E := E) (⋂ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hu
  | insert i s hi ih =>
    rw [Finset.set_biInter_insert]
    exact stein_inter (hf i) ih

lemma stein_poly [LocallyCompactSpace M] {U K : Set M}
    (hu : IsSteinOpen (E := E) U) (hk : IsCompact K) (hku : K ⊆ U) :
    ∃ W, IsSteinOpen (E := E) W ∧ K ⊆ W ∧
      IsCompact (closure W) ∧ closure W ⊆ U := by
  classical
  obtain ⟨hhc, hhu⟩ := hu.2.1 K hku hk
  obtain ⟨L, hl, hli, hlu⟩ := exists_compact_between hhc hu.1 hhu
  have hkh : K ⊆ HolomorphicHull (E := E) U K := fun x hx =>
    ⟨hku hx, fun f hf b hb => hb x hx⟩
  let B := L \ interior L
  have hsep (x : B) :
      ∃ f : M → ℂ, MDifferentiableOn (𝓘(ℂ, E)) (𝓘(ℂ)) f U ∧
        ∃ r : ℝ, (∀ y ∈ K, ‖f y‖ < r) ∧ r < ‖f x.val‖ := by
    have hn : x.val ∉ HolomorphicHull (E := E) U K :=
      fun h => x.property.2 (hli (subset_closure h))
    have he : ¬ (∀ (f : M → ℂ), MDifferentiableOn (𝓘(ℂ, E)) (𝓘(ℂ)) f U →
        ∀ b : ℝ, (∀ y ∈ K, ‖f y‖ ≤ b) → ‖f x.val‖ ≤ b) :=
      fun h => hn ⟨hlu x.property.1, h⟩
    push_neg at he
    obtain ⟨f, hf, b, hb, hlt⟩ := he
    obtain ⟨r, hbr, hr⟩ := exists_between hlt
    exact ⟨f, hf, r, fun y hy => (hb y hy).trans_lt hbr, hr⟩
  choose f hf r hr hfx using hsep
  let g (i : B) (y : M) : ℝ := ‖f i y‖
  have hg (i : B) : ContinuousOn (g i) U := (hf i).continuousOn.norm
  let O (i : B) := U ∩ g i ⁻¹' Ioi (r i)
  have ho : B ⊆ ⋃ i : B, O i := fun x hx =>
    mem_iUnion.2 ⟨⟨x,hx⟩, hlu hx.1, hfx ⟨x,hx⟩⟩
  obtain ⟨s, hs⟩ := (hl.diff isOpen_interior).elim_finite_subcover O
    (fun i => (hg i).isOpen_inter_preimage hu.1 isOpen_Ioi) ho
  let W := interior L ∩ ⋂ i ∈ s, U ∩ g i ⁻¹' Iio (r i)
  have hwu : W ⊆ U := fun _ hx => hlu (interior_subset hx.1)
  have hkw : K ⊆ W := fun x hx =>
    ⟨hli (subset_closure (hkh hx)), mem_iInter₂.2 fun i _ => ⟨hku hx, hr i x hx⟩⟩
  have hwopen : IsOpen W := isOpen_interior.inter
    (isOpen_biInter_finset fun i _ => (hg i).isOpen_inter_preimage hu.1 isOpen_Iio)
  have hwcl : closure W ⊆ L := hl.isClosed.closure_subset_iff.2
    (fun _ hx => interior_subset hx.1)
  refine ⟨W, stein_shrink hu hwopen hwu ?_, hkw,
    hl.of_isClosed_subset isClosed_closure hwcl, hwcl.trans hlu⟩
  intro C hc hcc x hx
  have hxL : x ∈ L := hwcl (closure_mono (fun _ hy => hy.1) hx)
  have hbound (i : B) (hi : i ∈ s) : g i x < r i := by
    have hb : ∃ b < r i, ∀ y ∈ C, g i y ≤ b := by
      rcases C.eq_empty_or_nonempty with h | h
      · exact ⟨r i - 1, by linarith, by simp [h]⟩
      · obtain ⟨y, hy, hym⟩ := hcc.exists_isMaxOn h ((hg i).mono (hc.trans hwu))
        exact ⟨g i y, (mem_iInter₂.1 (hc hy).2 i hi).2, hym⟩
    obtain ⟨b, hbr, hb⟩ := hb
    have hclosed : IsClosed (L ∩ g i ⁻¹' Iic b) :=
      ((hg i).mono hlu).preimage_isClosed_of_isClosed hl.isClosed isClosed_Iic
    have hsub : HolomorphicHull (E := E) W C ⊆ L ∩ g i ⁻¹' Iic b := by
      intro y hy
      exact ⟨interior_subset hy.1.1, hy.2 (f i) ((hf i).mono hwu) b hb⟩
    exact ((hclosed.closure_subset_iff.2 hsub hx).2 : g i x ≤ b).trans_lt hbr
  have hxint : x ∈ interior L := by
    by_contra h
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hs ⟨hxL,h⟩)
    exact (not_lt_of_ge (hbound i hi).le) hxi.2
  exact ⟨hxint, mem_iInter₂.2 fun i hi => ⟨hlu hxL, hbound i hi⟩⟩

lemma family_basis [FiniteDimensional ℂ E] (hu : IsSteinOpen (E := E) (univ : Set M))
    {K : Set M} (hk : IsCompact K) (h : SteinFamilyIntersection (E := E) K) :
    SteinNeighborhoodBasis (E := E) K := by
  classical
  letI : ProperSpace E := FiniteDimensional.proper ℂ E
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨F, hf, hF⟩ := h
  have hKF (i : F) : K ⊆ i.val := by
    rw [hF]
    exact sInter_subset_of_mem i.property
  have hex (i : F) := stein_poly (hf i.val i.property) hk (hKF i)
  choose P hp hkp hpc hpu using hex
  obtain ⟨W, hw, hkw, hwc, _⟩ := stein_poly hu hk (subset_univ K)
  intro V hv hkv
  have hcover : closure W \ V ⊆ ⋃ i : F, (closure (P i))ᶜ := by
    intro x hx
    by_contra hnx
    have hxK : x ∈ K := by
      rw [hF, mem_sInter]
      intro S hS
      by_contra hnS
      exact hnx (mem_iUnion.2 ⟨⟨S, hS⟩, fun h => hnS (hpu ⟨S,hS⟩ h)⟩)
    exact hx.2 (hkv hxK)
  obtain ⟨s, hs⟩ := (hwc.diff hv).elim_finite_subcover
    (fun i : F => (closure (P i))ᶜ) (fun i => isClosed_closure.isOpen_compl) hcover
  refine ⟨W ∩ ⋂ i ∈ s, P i, stein_inter hw (stein_finset P s hu hp),
    fun x hx => ⟨hkw hx, mem_iInter₂.2 fun i _ => hkp i hx⟩, ?_⟩
  intro x hx
  by_contra hn
  obtain ⟨i, hi, hni⟩ := mem_iUnion₂.1 (hs ⟨subset_closure hx.1, hn⟩)
  exact hni (subset_closure (mem_iInter₂.1 hx.2 i hi))

lemma basis_seq {K : Set M} (hk : IsCompact K) (h : SteinNeighborhoodBasis (E := E) K) :
    SteinSequenceIntersection (E := E) K := by
  classical
  have hex (n : ℕ) := h (Metric.thickening (1 / (n + 1 : ℝ)) K)
    Metric.isOpen_thickening (Metric.self_subset_thickening (by positivity) K)
  choose V hv hkv hvt using hex
  refine ⟨dissipate V, antitone_dissipate, ?_, ?_⟩
  · intro n
    induction n with
    | zero => simpa using hv 0
    | succ n ih =>
      rw [dissipate_succ]
      exact stein_inter ih (hv (n+1))
  · rw [iInter_dissipate]
    apply Subset.antisymm (subset_iInter hkv)
    intro x hx
    rw [← hk.isClosed.closure_eq, Metric.closure_eq_iInter_thickening]
    refine mem_iInter₂.2 fun δ hd => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
    exact Metric.thickening_mono hn.le K (hvt n (mem_iInter.1 hx n))

lemma seq_family {K : Set M} (h : SteinSequenceIntersection (E := E) K) :
    SteinFamilyIntersection (E := E) K := by
  obtain ⟨V, _, hv, hK⟩ := h
  refine ⟨range V, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact hv j
  · rw [sInter_range]
    exact hK

end OMA.P_mo_442036

open OMA.P_mo_442036

theorem OMA.solution : type_of% @OMA.S_mo_442036.main := by
  intro E M _ _ _ _ _ _ _ hu K hk
  exact ⟨⟨basis_seq hk, fun h => family_basis hu hk (seq_family h)⟩,
    ⟨seq_family, fun h => basis_seq hk (family_basis hu hk h)⟩⟩
