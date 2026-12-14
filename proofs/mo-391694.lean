import OMAStatements.S_mo_391694

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Set

lemma rig_fiber_iso {X Y : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (sY : Y ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType sX]
    (t : X) (ht : IsClosed ({t} : Set X)) :
    IsIso ((pullback.fst sX sY).fiberι t ≫ pullback.snd sX sY) := by
  let r := pullback.fst sX sY
  have H₁ : IsPullback (r.fiberι t) (r.fiberToSpecResidueField t) r (X.fromSpecResidueField t) :=
    IsPullback.of_hasPullback _ _
  have H := H₁.paste_horiz (IsPullback.of_hasPullback sX sY).flip
  have : IsIso (X.fromSpecResidueField t ≫ sX) := by
    rw [← SpecMap_residueFieldIsoBase_inv sX t ht]
    infer_instance
  exact H.isIso_fst_of_isIso

lemma rig_discrete {B X : Scheme} (b : B ⟶ X) (U : X.Opens) (t : X) (ht : t ∈ U)
    [IsFinite (b ∣_ U)] : DiscreteTopology (↥(b ⁻¹' ({t} : Set X))) := by
  let t' : ↥(U : Scheme) := ⟨t, ht⟩
  let i := (b ⁻¹ᵁ U).ι
  let F : Set B := b ⁻¹' {t}
  let D : Set (↥(↑(b ⁻¹ᵁ U) : Scheme)) := i ⁻¹' F
  have he : (b ∣_ U) ⁻¹' {t'} = D := by
    ext y
    change (b ∣_ U) y = t' ↔ b (i y) = t
    have H : U.ι ((b ∣_ U) y) = b (i y) := congrArg (fun f : (↑(b ⁻¹ᵁ U) : Scheme) ⟶ X => f y) (morphismRestrict_ι b U)
    rw [← H]
    exact ⟨fun h => congrArg (⇑U.ι) h, fun h => U.ι.isOpenEmbedding.injective h⟩
  have hd : _root_.IsDiscrete D := he ▸ (b ∣_ U).isDiscrete_preimage_singleton t'
  have hi : F ⊆ (b ⁻¹ᵁ U : Set B) := by
    intro y hy
    change b y = t at hy
    change b y ∈ U
    rw [hy]
    exact ht
  have : DiscreteTopology (↥D) := hd.to_subtype
  let m : F → D := fun a => ⟨⟨a.1, hi a.2⟩, a.2⟩
  have hm : Continuous m := (continuous_subtype_val.subtype_mk _).subtype_mk _
  exact DiscreteTopology.of_continuous_injective hm (fun a b h => Subtype.ext (congrArg (fun c => c.1.1) h))

lemma rig_match {W P B X : Type*} [TopologicalSpace W] [TopologicalSpace P]
    [TopologicalSpace B] {p : W → P} {r : P → X} {u : W → B} {b : B → X}
    (ho : IsOpenMap p) (hc : IsClosedMap p) (hu : Continuous u)
    (he : ∀ w, b (u w) = r (p w)) (w : W) (v : P) (hv : r v = r (p w))
    [ConnectedSpace (↥(r ⁻¹' {r (p w)}))] [DiscreteTopology (↥(b ⁻¹' {r (p w)}))] :
    ∃ w', p w' = v ∧ u w' = u w := by
  let t := r (p w)
  let U : ↥((r ∘ p) ⁻¹' {t}) → ↥(b ⁻¹' {t}) := fun a => ⟨u a, (he a).trans a.property⟩
  have H : Continuous U := (hu.comp continuous_subtype_val).subtype_mk _
  let w₀ : ↥((r ∘ p) ⁻¹' {t}) := ⟨w, rfl⟩
  let C := U ⁻¹' {U w₀}
  have hC : IsClopen C := ⟨isClosed_singleton.preimage H, (isOpen_discrete _).preimage H⟩
  let F := ({t} : Set X).preimage r
  have ho' := ho.restrictPreimage F
  have hc' := hc.restrictPreimage F
  have Hcl : IsClopen ((F.restrictPreimage p) '' C) := ⟨hc' C hC.1, ho' C hC.2⟩
  have HH := Hcl.eq_univ ⟨_, w₀, rfl, rfl⟩
  have hv' : (⟨v, hv⟩ : F) ∈ (F.restrictPreimage p) '' C := by rw [HH]; trivial
  obtain ⟨a, ha, ha'⟩ := hv'
  exact ⟨a, congrArg Subtype.val ha', congrArg Subtype.val ha⟩

lemma rig_toImage_surj {W T : Scheme} (h : W ⟶ T) [IsProper h] :
    Function.Surjective (⇑h.toImage) := by
  have hd : DenseRange (⇑h.toImage) := h.toImage.denseRange
  have hc : IsClosed (range (⇑h.toImage)) := h.toImage.isClosedMap.isClosed_range
  exact Set.range_eq_univ.mp (hc.closure_eq ▸ hd.closure_eq)

set_option maxHeartbeats 1000000 in
lemma rig_proof {X Y Z W : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (sY : Y ⟶ Spec (CommRingCat.of ℂ)) (sZ : Z ⟶ Spec (CommRingCat.of ℂ))
    (p : W ⟶ pullback sX sY) (f : W ⟶ Z) (x : X) (z : Z)
    [IsIntegral X] [IsIntegral Y] [IsProper sX] [IsProper sY] [IsProper sZ]
    [IsFinite p] [Flat p] [Surjective p]
    (hf : f ≫ sZ = (p ≫ pullback.fst sX sY) ≫ sX) (hx : IsClosed ({x} : Set X))
    (hc : ∀ w : (p ≫ pullback.fst sX sY).fiber x,
      f (((p ≫ pullback.fst sX sY).fiberι x) w) = z) :
    ∃ (B : Scheme) (b : B ⟶ X) (u : W ⟶ B) (v : B ⟶ Z),
      IsFinite b ∧ Surjective b ∧ u ≫ b = p ≫ pullback.fst sX sY ∧
        u ≫ v = f ∧ v ≫ sZ = b ≫ sX := by
  classical
  let r := pullback.fst sX sY
  let q := p ≫ r
  let g := pullback.fst sX sZ
  let k := pullback.snd sX sZ
  let h := pullback.lift q f hf.symm
  let u := h.toImage
  let i := h.imageι
  let b := i ≫ g
  have hq : h ≫ g = q := pullback.lift_fst _ _ _
  have hv : h ≫ k = f := pullback.lift_snd _ _ _
  have hb : u ≫ b = q := by simpa only [b, ← Category.assoc, u, i, Scheme.Hom.toImage_imageι] using hq
  have hbu (w : W) : b (u w) = r (p w) := congrArg (fun a : W ⟶ X => a w) hb
  have hiu (w : W) : i (u w) = h w := by
    change (u ≫ i) w = h w
    exact congrArg (fun a : W ⟶ pullback sX sZ => a w) h.toImage_imageι
  have hN : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have hP : IsLocallyNoetherian (pullback sX sY) := inferInstance
  have hpOpen : UniversallyOpen p := inferInstance
  have hsY : UniversallyOpen sY := inferInstance
  have hqOpen : IsOpenMap (⇑q) := r.isOpenMap.comp p.isOpenMap
  have hqp : IsProper q := by change IsProper (p ≫ pullback.fst sX sY); infer_instance
  have hg : IsProper g := by dsimp [g]; infer_instance
  have hhg : IsProper (h ≫ g) := hq ▸ hqp
  have hh : IsProper h := IsProper.of_comp h g
  have hbp : IsProper b := by dsimp [b, i]; infer_instance
  have hfin : (⇑h '' (⇑(h ≫ g) ⁻¹' ({x} : Set X))).Finite := by
    have hIso : IsIso (g.fiberι x ≫ k) := rig_fiber_iso sX sZ x hx
    have hInj := (g.fiberι x ≫ k).homeomorph.injective
    have hl (w : W) (hw : w ∈ (h ≫ g) ⁻¹' ({x} : Set X)) :
        ∃ a : g.fiber x, (g.fiberι x) a = h w ∧ (g.fiberι x ≫ k) a = z := by
      have hw' : q w = x := by simpa only [hq, Set.mem_preimage, Set.mem_singleton_iff] using hw
      have H : w ∈ range (⇑(q.fiberι x)) := by rw [q.range_fiberι]; exact hw'
      obtain ⟨a, ha⟩ := H
      have hfw : f w = z := ha ▸ hc a
      have H' : h w ∈ range (⇑(g.fiberι x)) := by rw [g.range_fiberι]; exact hw
      obtain ⟨a', ha'⟩ := H'
      refine ⟨a', ha', ?_⟩
      change k (g.fiberι x a') = z
      rw [ha', ← Scheme.Hom.comp_apply, hv, hfw]
    apply Set.Subsingleton.finite
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    obtain ⟨a, ha, hza⟩ := hl w hw
    obtain ⟨a', ha', hza'⟩ := hl w' hw'
    exact ha.symm.trans ((congrArg (⇑(g.fiberι x)) (hInj (hza.trans hza'.symm))).trans ha')
  obtain ⟨U, hxU, hU⟩ := exists_finite_imageι_comp_morphismRestrict_of_finite_image_preimage h g x hfin
  have hU' : IsFinite (b ∣_ U) := hU
  have hyC : CompactSpace (↥Y) := QuasiCompact.compactSpace_of_compactSpace sY
  obtain ⟨y, _, hy⟩ := (isClosed_univ : IsClosed (univ : Set Y)).exists_closed_singleton Set.univ_nonempty
  let e := pointOfClosedPoint sY y hy
  have he : e ≫ sY = 𝟙 _ := pointOfClosedPoint_comp sY y hy
  let j : X ⟶ pullback sX sY := pullback.lift (𝟙 X) (sX ≫ e) (by rw [Category.assoc, he, Category.comp_id, Category.id_comp])
  have hj : j ≫ r = 𝟙 X := pullback.lift_fst _ _ _
  have hjp (t : X) : r (j t) = t := congrArg (fun a : X ⟶ X => a t) hj
  let d := pullback.fst p j ≫ h
  have hd : d ≫ g = pullback.snd p j := by
    change (pullback.fst p j ≫ h) ≫ g = _
    rw [Category.assoc, hq]
    change pullback.fst p j ≫ p ≫ r = _
    rw [pullback.condition_assoc, hj, Category.comp_id]
  have hdg : IsFinite (d ≫ g) := hd ▸ (inferInstance : IsFinite (pullback.snd p j))
  have hdP : IsProper d := IsProper.of_comp d g
  have hJ : JacobsonSpace (↥X) := LocallyOfFiniteType.jacobsonSpace sX
  have hD : Dense ((↑U : Set X) ∩ closedPoints X) := by
    intro t
    rw [JacobsonSpace.closure_inter_closedPoints_eq_closure U.isOpen.isLocallyClosed]
    exact U.isOpen.dense ⟨x, hxU⟩ t
  have hR : range (⇑h) ⊆ range (⇑d) := by
    rintro _ ⟨w, rfl⟩
    refine (hD.preimage hqOpen).induction (P := fun w => h w ∈ range (⇑d)) ?_ (d.isClosedMap.isClosed_range.preimage h.continuous) w
    intro a ha
    have ha' : r (p a) ∈ U ∧ IsClosed ({r (p a)} : Set X) := ha
    have hC : ConnectedSpace (↥(r ⁻¹' {r (p a)})) := by
      have hI : IsIso (r.fiberι (r (p a)) ≫ pullback.snd sX sY) := rig_fiber_iso sX sY _ ha'.2
      let E := (asIso (r.fiberι (r (p a)) ≫ pullback.snd sX sY)).symm.hom.homeomorph.trans (r.fiberHomeo (r (p a)))
      exact E.surjective.connectedSpace E.continuous
    have hDisc : DiscreteTopology (↥(b ⁻¹' {r (p a)})) := rig_discrete b U (r (p a)) ha'.1
    obtain ⟨a', ha'p, ha'u⟩ := rig_match p.isOpenMap p.isClosedMap u.continuous hbu a (j (r (p a))) (hjp _)
    obtain ⟨v, hv', _⟩ := Scheme.Pullback.exists_preimage_pullback a' (r (p a)) ha'p
    refine ⟨v, ?_⟩
    change h ((pullback.fst p j) v) = h a
    rw [hv', ← hiu, ← hiu, ha'u]
  have hbf : IsFinite b := by
    have : LocallyQuasiFinite b := LocallyQuasiFinite.of_finite_preimage_singleton (f := b) (by
      intro t
      have H := ((d ≫ g).finite_preimage_singleton t).image (⇑d)
      refine (H.preimage i.isClosedEmbedding.injective.injOn).subset ?_
      intro a ha
      obtain ⟨w, rfl⟩ := rig_toImage_surj h a
      obtain ⟨v, hv'⟩ := hR (mem_range_self w)
      refine ⟨v, ?_, hv'.trans (hiu w).symm⟩
      change g (d v) = t
      rw [hv', ← hiu]
      exact ha)
    exact IsFinite.of_isProper_of_locallyQuasiFinite b
  have hbs : Surjective b := by
    constructor
    intro t
    obtain ⟨w, hw⟩ := p.surjective (j t)
    exact ⟨u w, (hbu w).trans (by rw [hw, hjp])⟩
  refine ⟨h.image, b, u, i ≫ k, hbf, hbs, hb, ?_, ?_⟩
  · simpa only [← Category.assoc, u, i, Scheme.Hom.toImage_imageι] using hv
  · simpa only [Category.assoc, b, k, g] using congrArg (fun a : pullback sX sZ ⟶ _ => i ≫ a) (pullback.condition (f := sX) (g := sZ)).symm

theorem OMA.solution : type_of% @OMA.S_mo_391694.main := by
  intro X Y Z W sX sY sZ p f x z q iX iY iZ _ _ _ pX pY pZ fp flp sp hf hx hz hc
  obtain ⟨B, b, u, v, hB, hS, hq, hf', hv⟩ := @rig_proof X Y Z W sX sY sZ p f x z iX iY pX pY pZ fp flp sp hf hx hc
  exact ⟨W, B, 𝟙 W, b, u, v, inferInstance, inferInstance, inferInstance, hB, hS,
    hq.trans (Category.id_comp q).symm, hf'.trans (Category.id_comp f).symm, hv⟩
