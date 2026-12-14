import OMAStatements.S_mo_295582

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open OMA.S_mo_295582

universe u

noncomputable section

private theorem chosenFirst (K : Type u) [Field K] (W : PositiveVariety K) :
    ∃ (m : Ordinal.{u + 1}) (h : 0 < m) (e : Set.Iio m ≃ PositiveVariety K),
      e ⟨0, h⟩ = W ∧
      ∀ V : Variety K, (∃ i, (e i).1 = V) ↔ 0 < topologicalKrullDim V.X := by
  classical
  let r : PositiveVariety K → PositiveVariety K → Prop := WellOrderingRel
  let : IsWellOrder (PositiveVariety K) r := WellOrderingRel.isWellOrder
  let m := Ordinal.type r
  have hm : 0 < m := lt_of_le_of_lt zero_le (Ordinal.typein_lt_type r W)
  let i : Set.Iio m := ⟨0, hm⟩
  let e : Set.Iio m ≃ PositiveVariety K := (Ordinal.enum r).toEquiv
  let listed := e.trans (Equiv.swap (e i) W)
  refine ⟨m, hm, listed, Equiv.swap_apply_left _ _, fun V => ⟨?_, ?_⟩⟩
  · rintro ⟨j, rfl⟩
    exact (listed j).2
  · intro hV
    obtain ⟨j, hj⟩ := listed.surjective ⟨V, hV⟩
    exact ⟨j, congrArg Subtype.val hj⟩

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

private theorem map_constants (V : Variety K) :
    Spec.map (functionConstants V) = genericMorphism V ≫ V.π :=
  (Spec.map_surjective _).choose_spec

omit [Algebra K F] in
private theorem point_of_stalk (V : Variety K) (x : V.X)
    (e : V.X.presheaf.stalk x ⟶ CommRingCat.of F) [IsLocalHom e.hom] :
    (Spec.map e ≫ V.X.fromSpecStalk x)
      (IsLocalRing.closedPoint (CommRingCat.of F)) = x := by
  calc
    _ = V.X.fromSpecStalk x (Spec.map e (IsLocalRing.closedPoint (CommRingCat.of F))) :=
      Scheme.Hom.comp_apply _ _ _
    _ = V.X.fromSpecStalk x (IsLocalRing.closedPoint (V.X.presheaf.stalk x)) :=
      congrArg (V.X.fromSpecStalk x) Spec_closedPoint
    _ = x := Scheme.fromSpecStalk_closedPoint

private theorem atGeneric (V : Variety K)
    (p : Spec (CommRingCat.of F) ⟶ V.X) :
    (p ≫ V.π = Spec.map (CommRingCat.ofHom (algebraMap K F)) ∧
        p (IsLocalRing.closedPoint (CommRingCat.of F)) = genericPoint V.X) ↔
      ∃ e : V.X.functionField ⟶ CommRingCat.of F,
        functionConstants V ≫ e = CommRingCat.ofHom (algebraMap K F) ∧
        p = Spec.map e ≫ genericMorphism V := by
  constructor
  · obtain ⟨⟨x, e, he⟩, rfl⟩ :=
      (SpecToEquivOfLocalRing V.X (CommRingCat.of F)).symm.surjective p
    change (_ ∧ (Spec.map e ≫ V.X.fromSpecStalk x)
      (IsLocalRing.closedPoint (CommRingCat.of F)) = _) → _
    let : IsLocalHom e.hom := he
    rintro ⟨hover, hpoint⟩
    rw [point_of_stalk V x e] at hpoint
    subst x
    refine ⟨e, Spec.map_injective ?_, rfl⟩
    rwa [Spec.map_comp, map_constants, ← Category.assoc]
  · rintro ⟨e, he, rfl⟩
    refine ⟨?_, point_of_stalk V (genericPoint V.X) e⟩
    rw [Category.assoc, ← map_constants, ← Spec.map_comp, he]

private theorem positive_of_nontrivial (X : Scheme.{u}) [IsIntegral X] [Nontrivial X] :
    0 < topologicalKrullDim X := by
  obtain ⟨x, hx⟩ := exists_ne (genericPoint X)
  let : PartialOrder X := specializationOrder X
  let e := (irreducibleSetEquivPoints (α := X)).symm
  have hle : x ≤ genericPoint X := genericPoint_specializes x
  have hlt : x < genericPoint X := lt_of_le_of_ne hle hx
  exact Order.krullDim_pos_iff.mpr ⟨e x, e (genericPoint X), e.strictMono hlt⟩

private abbrev lineProjection (V : Variety K) :
    AffineSpace (PUnit.{u + 1}) V.X ⟶ V.X :=
  AffineSpace (PUnit.{u + 1}) V.X ↘ V.X

private def affineLine (V : Variety K) : Variety K where
  X := AffineSpace (PUnit.{u + 1}) V.X
  π := lineProjection V ≫ V.π
  geometricallyIntegral := by
    constructor
    intro L _ y Z fst snd h
    let Y := pullback V.π y
    have : IsIntegral Y :=
      GeometricallyIntegral.geometrically_isIntegral y _ _ (IsPullback.of_hasPullback V.π y)
    let hline := AffineSpace.isPullback_map (n := PUnit.{u + 1}) (pullback.fst V.π y)
    let hcomp := hline.paste_vert (IsPullback.of_hasPullback V.π y)
    exact IsIntegral.of_isIso (h.isoIsPullback _ _ hcomp).inv
  locallyOfFiniteType := inferInstance
  quasiCompact := inferInstance
  separated := inferInstance

private theorem positive_affineLine (V : Variety K) [Subsingleton V.X] :
    0 < topologicalKrullDim (affineLine V).X := by
  let R := CommRingCat.of (MvPolynomial (PUnit.{u + 1}) Γ(V.X, ⊤))
  let e : (affineLine V).X ≅ Spec R := AffineSpace.isoOfIsAffine _ _
  have h : ¬ Subsingleton (affineLine V).X := by
    intro hs
    have : Subsingleton (Spec R) := e.hom.homeomorph.subsingleton_congr.mp hs
    have hf : IsField R := PrimeSpectrum.t1Space_iff_isField.mp
      (inferInstance : T1Space (Spec R))
    let : Field R := hf.toField
    have hu : IsUnit (MvPolynomial.X PUnit.unit : R) :=
      isUnit_iff_ne_zero.mpr (MvPolynomial.X_ne_zero _)
    have hzero := hu.map (MvPolynomial.eval (R := Γ(V.X, ⊤)) (fun _ : PUnit.{u + 1} => 0))
    simp at hzero
  let : Nontrivial (affineLine V).X := not_subsingleton_iff_nontrivial.mp h
  exact positive_of_nontrivial _

theorem OMA.solution : type_of% @OMA.S_mo_295582.main := by
  refine ⟨chosenFirst, fun _ _ _ _ _ V p => atGeneric V p, ?_⟩
  intro K F _ _ _ m listed embeddings V
  have pointOn (W : PositiveVariety K) : Nonempty (RationalPoint W.1 F) := by
    have h := embeddings (listed.symm W)
    rw [listed.apply_symm_apply] at h
    obtain ⟨e, he⟩ := h
    refine ⟨⟨Spec.map e ≫ genericMorphism W.1, ?_⟩⟩
    rw [Category.assoc, ← map_constants, ← Spec.map_comp, he]
  by_cases h : 0 < topologicalKrullDim V.X
  · exact pointOn ⟨V, h⟩
  · have : Subsingleton V.X :=
      (subsingleton_or_nontrivial V.X).resolve_right (fun _ => h (positive_of_nontrivial _))
    obtain ⟨p, hp⟩ := (pointOn ⟨affineLine V, positive_affineLine V⟩).some
    exact ⟨⟨p ≫ lineProjection V, (Category.assoc p (lineProjection V) V.π).trans hp⟩⟩

end
