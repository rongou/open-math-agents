import OMAStatements.S_mo_307590

open OMA.S_mo_307590
open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

namespace OMA.P_mo_307590

universe u

def origin : strip.{u} 0 1 :=
  ULift.up ⟨(0,0), by norm_num, by norm_num⟩

theorem origin_initial : (OpenNhds.map (stripAddition 0 1) origin.{u}).Initial := by
  apply Functor.initial_of_exists_of_isCofiltered
  · intro U
    let g : strip.{u} 0 1 → ℝ × ℝ := fun x => x.down.val
    have hg : IsInducing g := IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    obtain ⟨V, hV, eV⟩ := hg.isOpen_iff.mp U.1.isOpen
    have ho : (0,0) ∈ V := by
      have h := U.2
      change origin ∈ (U.1 : Set (strip.{u} 0 1)) at h
      rw [← eV] at h
      exact h
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV _ ho
    let W : Opens (realLine.{u}) := ⟨{x | x.down < r},
      isOpen_Iio.preimage continuous_uliftDown⟩
    have hw : stripAddition 0 1 origin.{u} ∈ W := by
      change (0 : ℝ) + 0 < r
      simpa using hr
    refine ⟨⟨W, hw⟩, ⟨homOfLE ?_⟩⟩
    change ∀ x : strip.{u} 0 1, (stripAddition 0 1) x ∈ W → x ∈ U.1
    intro x hx
    change x.down.val.1 + x.down.val.2 < r at hx
    have h1 := x.down.property.1.1
    have h2 := x.down.property.2
    change 0 ≤ x.down.val.2 at h2
    change x ∈ (U.1 : Set (strip.{u} 0 1))
    rw [← eV]
    apply hball
    change dist x.down.val (0,0) < r
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg h1, abs_of_nonneg h2]
    constructor <;> linarith
  · intro d c s s'
    exact ⟨c, 𝟙 _, Subsingleton.elim _ _⟩

noncomputable def stalkIso {X Y : TopCat.{u}} (k : Type u) [Field k]
    (f : X ⟶ Y) (x : X) [(OpenNhds.map f x).Initial] :
    TopCat.Sheaf.pushforward (ModuleCat.{u} k) f ⋙
      (TopCat.Sheaf.forget (ModuleCat.{u} k) Y ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) (f x)) ≅
    TopCat.Sheaf.forget (ModuleCat.{u} k) X ⋙ TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x := by
  let C := ModuleCat.{u} k
  have hIso (F : X.Sheaf C) : IsIso (TopCat.Presheaf.stalkPushforward C f F.1 x) := by
    convert!
      (Functor.Final.colimitIso (OpenNhds.map f x).op
        ((OpenNhds.inclusion x).op ⋙ F.1)).isIso_hom
    refine TopCat.Presheaf.stalk_hom_ext _ fun U hU ↦
      (TopCat.Presheaf.stalkPushforward_germ _ f F.1 _ x hU).trans ?_
    symm
    exact colimit.ι_pre ((OpenNhds.inclusion x).op ⋙ F.1) (OpenNhds.map f x).op _
  refine NatIso.ofComponents (fun F => @asIso C _ _ _ _ (hIso F)) ?_
  intro F G m
  change (TopCat.Presheaf.stalkFunctor C (f x)).map ((TopCat.Presheaf.pushforward C f).map m.1) ≫
    TopCat.Presheaf.stalkPushforward C f G.1 x =
    TopCat.Presheaf.stalkPushforward C f F.1 x ≫ (TopCat.Presheaf.stalkFunctor C x).map m.1
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hU
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc,
    TopCat.Presheaf.stalkPushforward_germ_assoc, TopCat.Presheaf.stalkPushforward_germ,
    TopCat.Presheaf.stalkFunctor_map_germ] <;> rfl

theorem constant_nonzero (k : Type u) [Field k] (X : TopCat.{u}) (x : X) :
    ¬ IsZero ((TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x).obj
      (constantCoefficients k X).1) := by
  intro h
  let F := (Functor.const (Opens X)ᵒᵖ).obj (ModuleCat.of.{u} k k)
  let S := TopCat.Presheaf.stalkFunctor (ModuleCat.{u} k) x
  have hi : IsIso (S.map (toSheafify (Opens.grothendieckTopology X) F)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{u} k) F
  have hz : IsZero (S.obj F) :=
    h.of_iso (@asIso (ModuleCat.{u} k) _ _ _ _ hi)
  have e : S.obj F ≅ ModuleCat.of.{u} k k :=
    (colimit.isColimit ((Functor.const (OpenNhds x)ᵒᵖ).obj (ModuleCat.of.{u} k k))).coconePointUniqueUpToIso
      (isColimitConstCocone _ _)
  have hz' := hz.of_iso e.symm
  have hs := ModuleCat.subsingleton_of_isZero hz'
  exact zero_ne_one (hs.elim (0 : k) 1)

set_option maxHeartbeats 2000000 in
theorem counterexample (k : Type u) [Field k] :
    ¬ Nonempty (convolution k 0 1 ≅ (DerivedCategory.singleFunctor
      (ModuleSheaf k realLine.{u}) 1).obj (closedRaySheaf k 0)) := by
  intro h
  let C := ModuleCat.{u} k
  let f := stripAddition.{u} 0 1
  let x := origin.{u}
  let y := f x
  let A := ModuleSheaf k realLine.{u}
  let B := ModuleSheaf k (strip.{u} 0 1)
  let P := TopCat.Sheaf.pushforward C f
  let T := TopCat.Sheaf.forget C realLine.{u} ⋙ TopCat.Presheaf.stalkFunctor C y
  let U := TopCat.Sheaf.forget C (strip.{u} 0 1) ⋙ TopCat.Presheaf.stalkFunctor C x
  let I := injectiveResolution (stripSheaf k 0 1)
  let K := I.cocomplex.extend ComplexShape.embeddingUpNat
  let L := (P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  obtain ⟨e⟩ := h
  have he : L.homology 1 ≅ closedRaySheaf k 0 :=
    ((DerivedCategory.homologyFunctorFactors A 1).app L).symm ≪≫
      (DerivedCategory.homologyFunctor A 1).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A 1).app _
  haveI : (OpenNhds.map f x).Initial := origin_initial
  have ni : P ⋙ T ≅ U := stalkIso k f x
  have hk : K.ExactAt 1 := by
    apply (I.cocomplex.extend_exactAt_iff ComplexShape.embeddingUpNat (j := 1) (j' := 1) rfl).2
    exact I.cocomplex_exactAt_succ 0
  have hku : ((K.sc 1).map U).Exact :=
    (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (K.sc 1)).mp hk x
  haveI : P.PreservesZeroMorphisms := by dsimp [P, C]; infer_instance
  haveI : T.PreservesZeroMorphisms := by dsimp [T, C]; infer_instance
  haveI : U.PreservesZeroMorphisms := by dsimp [U, C]; infer_instance
  have hlt : ((L.sc 1).map T).Exact := by
    change ((K.sc 1).map (P ⋙ T)).Exact
    exact (ShortComplex.exact_iff_of_iso ((K.sc 1).mapNatIso ni)).mpr hku
  have hz : IsZero (T.obj (closedRaySheaf k 0)) :=
    ((ShortComplex.exact_iff_isZero_homology _).mp hlt).of_iso
      ((T.mapIso he).symm ≪≫ ((L.sc 1).mapHomologyIso T).symm)
  let z : closedRay.{u} 0 := ⟨y, by change 0 ≤ (0 : ℝ) + 0; norm_num⟩
  have hi : IsInducing (rayInclusion 0 : closedRay.{u} 0 ⟶ realLine.{u}) :=
    IsInducing.subtypeVal
  let F := constantCoefficients k (closedRay.{u} 0)
  haveI := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing C hi F.1 z
  exact constant_nonzero k _ z (hz.of_iso (asIso (TopCat.Presheaf.stalkPushforward C (rayInclusion 0) F.1 z)).symm)

end OMA.P_mo_307590

open OMA.P_mo_307590

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307590.main) := by
  intro h
  exact counterexample _ (h (ULift ℚ) 0 1 (by norm_num))
