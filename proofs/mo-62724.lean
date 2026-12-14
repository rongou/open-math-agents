import OMAStatements.S_mo_62724

open OMA.S_mo_62724
open Polynomial MulAction
open scoped Pointwise Polynomial

private theorem orbit_poly (G F : Type*) [Group G] [Field F]
    [MulSemiringAction G F] (x : F) (h : (orbit G x).Finite) :
    ∃ p : Polynomial (FixedPoints.subfield G F), p.Monic ∧
      aeval x p = 0 ∧
      (p.map (algebraMap (FixedPoints.subfield G F) F)).Splits ∧
      (p.map (algebraMap (FixedPoints.subfield G F) F)).Separable := by
  classical
  letI : Fintype (orbit G x) := h.fintype
  let q : F[X] := ∏ y : orbit G x, (X - C (y : F))
  have hq : q.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hinv (g : G) : g • q = q := by
    unfold q
    rw [Finset.smul_prod']
    exact Fintype.prod_bijective (g • ·) (MulAction.bijective g) _ _ fun y => by
      rw [smul_sub, smul_X, smul_C, orbit.coe_smul]
  have hc : (↑q.coeffs : Set F) ⊆ (FixedPoints.subfield G F).toSubring := by
    intro c hc
    obtain ⟨n, _, rfl⟩ := mem_coeffs_iff.mp hc
    intro g
    rw [← coeff_smul, hinv]
  let p := q.toSubring (FixedPoints.subfield G F).toSubring hc
  have hm : p.map (algebraMap (FixedPoints.subfield G F) F) = q :=
    map_toSubring _ _ _
  refine ⟨p, (monic_toSubring q _ hc).mpr hq, ?_, ?_, ?_⟩
  · rw [aeval_def, eval₂_eq_eval_map, hm]
    unfold q
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨x, mem_orbit_self x⟩ : orbit G x)) (by simp)
  · rw [hm]
    exact Splits.prod fun _ _ => Splits.X_sub_C _
  · rw [hm]
    exact separable_prod_X_sub_C_iff.mpr Subtype.val_injective

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_62724.main := by
  classical
  intro L _ H hc
  letI : TopologicalSpace L := ⊥
  letI : DiscreteTopology L := ⟨rfl⟩
  change IsCompact (Set.range fun g : H => (g.val : L → L)) at hc
  let K := FixedPoints.subfield H L
  change IsGalois K L ∧ _ ∧ _
  have hf (x : L) : (orbit H x).Finite := by
    have he := (hc.image (continuous_apply x)).finite_of_discrete
    convert he using 1
    ext y
    simp only [Set.mem_image, Set.mem_range, mem_orbit_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g.val, ⟨g, rfl⟩, rfl⟩
    · rintro ⟨f, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
  have hp (x : L) := orbit_poly H L x (hf x)
  have hi (x : L) : IsIntegral K x := by
    obtain ⟨p, hm, he, _, _⟩ := hp x
    exact ⟨p, hm, he⟩
  haveI : IsGalois K L := by
    refine isGalois_iff.mpr ⟨⟨fun x => ?_⟩, normal_iff.mpr (fun x => ⟨hi x, ?_⟩)⟩
    · obtain ⟨p, _, he, _, hs⟩ := hp x
      exact ((separable_map _).mp hs).of_dvd (minpoly.dvd K x he)
    · obtain ⟨p, hm, he, hs, _⟩ := hp x
      have hd : minpoly K x ∣ p := minpoly.dvd K x he
      exact hs.of_dvd (hm.map (algebraMap K L)).ne_zero (map_dvd (algebraMap K L) hd)
  refine ⟨inferInstance, ?_, ⟨InfiniteGalois.IntermediateFieldEquivClosedSubgroup⟩⟩
  let f : (L ≃ₐ[K] L) →* (L ≃+* L) :=
    { toFun := AlgEquiv.toRingEquiv, map_one' := rfl, map_mul' := fun _ _ => rfl }
  let J := H.comap f
  have hcont : Continuous (fun g : L ≃ₐ[K] L => (g : L → L)) := by
    apply continuous_pi
    intro x
    apply IsLocallyConstant.continuous
    rw [IsLocallyConstant.iff_exists_open]
    intro g
    let E := IntermediateField.adjoin K ({x} : Set L)
    letI : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional (hi x)
    refine ⟨g • (E.fixingSubgroup : Set (L ≃ₐ[K] L)),
      E.fixingSubgroup_isOpen.leftCoset g, mem_own_leftCoset E.fixingSubgroup.toSubmonoid g, ?_⟩
    intro g' hg'
    have hh := (mem_leftCoset_iff g).mp hg'
    have hx := (IntermediateField.mem_fixingSubgroup_iff E _).mp hh x
      (IntermediateField.mem_adjoin_simple_self K x)
    change g.symm (g' x) = x at hx
    exact g.symm.injective (hx.trans (g.symm_apply_apply x).symm)
  have hj : IsClosed (J : Set (L ≃ₐ[K] L)) := by
    convert hc.isClosed.preimage hcont using 1
    ext g
    constructor
    · intro hg
      exact ⟨⟨g.toRingEquiv, hg⟩, rfl⟩
    · rintro ⟨h, he⟩
      change g.toRingEquiv ∈ H
      have hh : h.val = g.toRingEquiv := RingEquiv.ext (congrFun he)
      rw [← hh]
      exact h.property
  let Cj : ClosedSubgroup (L ≃ₐ[K] L) := ⟨J, hj⟩
  have hfix : IntermediateField.fixedField J = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hxx : x ∈ FixedPoints.subfield H L := by
      intro h
      let a : L ≃ₐ[K] L := { h.val with
        commutes' := fun k => k.property h }
      exact hx a h.property
    exact IntermediateField.mem_bot.mpr ⟨⟨x, hxx⟩, rfl⟩
  have hh := InfiniteGalois.fixingSubgroup_fixedField Cj
  change (IntermediateField.fixedField J).fixingSubgroup = J at hh
  rw [hfix, IntermediateField.fixingSubgroup_bot] at hh
  intro g
  change g ∈ J
  rw [← hh]
  trivial
