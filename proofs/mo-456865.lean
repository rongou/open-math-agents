import OMAStatements.S_mo_456865
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Topology.Sets.OpenCover

/- Crux, flat base change in degree zero. For every field k in universe u,
   every F X : Over (Spec (.of k)) with IsProjectiveVariety X, and every
   L : X.left.Modules with IsLineBundle L, the morphism
   (Modules.pullbackPushforwardAdjunction (fst F X).left).homEquiv _ _
     (evaluate (fst F X) (snd F X) L)
   from the pullback along F.hom of the pushforward along X.hom of L to
   the pushforward along (fst F X).left of the pullback along (snd F X).left
   of L is an isomorphism. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry Scheme Scheme.Modules OMA.S_mo_456865

universe u

namespace OMA.Mo456865

private noncomputable def affineΓPushforward {R S : CommRingCat.{u}} (f : R ⟶ S) :
    Modules.pushforward (Spec.map f) ⋙ moduleSpecΓFunctor (R := R) ≅
      moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars f.hom := by
  refine NatIso.ofComponents (fun M => ?_) ?_
  · refine ModuleCat.isoMk (Iso.refl _) ?_
    intro r
    ext x
    let y : Γ(M, ⊤) := x
    change (Scheme.ΓSpecIso S).inv (f r) • y =
      ((Spec.map f).appTop ((Scheme.ΓSpecIso R).inv r)) • y
    exact congrArg (fun s : Γ(Spec S, ⊤) => s • y)
      (congrArg (fun g : R ⟶ Γ(Spec S, ⊤) => g r) (Scheme.ΓSpecIso_inv_naturality f))
  · intro M N g
    ext x
    rfl

private noncomputable def affinePullMap {R S : CommRingCat.{u}} (f : R ⟶ S)
    (M : (Spec R).Modules) :
    (ModuleCat.extendScalars f.hom).obj (moduleSpecΓFunctor.obj M) ⟶
      moduleSpecΓFunctor.obj ((Modules.pullback (Spec.map f)).obj M) :=
  ((ModuleCat.extendRestrictScalarsAdj f.hom).homEquiv _ _).symm
    (moduleSpecΓFunctor.map ((Modules.pullbackPushforwardAdjunction (Spec.map f)).unit.app M) ≫
      (affineΓPushforward f).hom.app _)

private theorem affinePullMap_isIso {R S : CommRingCat.{u}} (f : R ⟶ S)
    (M : (Spec R).Modules) [IsIso M.fromTildeΓ] : IsIso (affinePullMap f M) := by
  let tR := tilde.adjunction (R := R)
  let tS := tilde.adjunction (R := S)
  let e := ModuleCat.extendRestrictScalarsAdj f.hom
  let p := Modules.pullbackPushforwardAdjunction (Spec.map f)
  let n := affineΓPushforward f
  let a := (tR.comp p).ofNatIsoRight n
  let c := e.comp tS
  let i := c.leftAdjointUniq a
  let N := moduleSpecΓFunctor.obj M
  have step : (tS.homEquiv _ _) (i.hom.app N ≫ (Modules.pullback (Spec.map f)).map (tR.counit.app M)) =
      affinePullMap f M := by
    apply (e.homEquiv _ _).injective
    have hComp := congrFun (congrFun (Adjunction.comp_homEquiv e tS) N)
      ((Modules.pullback (Spec.map f)).obj M)
    have hApply := congrFun (congrArg DFunLike.coe hComp)
      (i.hom.app N ≫ (Modules.pullback (Spec.map f)).map (tR.counit.app M))
    calc
      _ = (c.homEquiv N ((Modules.pullback (Spec.map f)).obj M))
          (i.hom.app N ≫ (Modules.pullback (Spec.map f)).map (tR.counit.app M)) := hApply.symm
      _ = _ := by
        rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app]
        change a.unit.app N ≫ (moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars f.hom).map
          ((Modules.pullback (Spec.map f)).map (tR.counit.app M)) = _
        have unit_a : a.unit.app N = tR.unit.app N ≫
            moduleSpecΓFunctor.map (p.unit.app ((tilde.functor R).obj N)) ≫ n.hom.app _ := by
          rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply,
            Adjunction.homEquiv_id, Adjunction.comp_unit_app]
          simp
        rw [unit_a, Category.assoc, Category.assoc, ← n.hom.naturality]
        change tR.unit.app N ≫ moduleSpecΓFunctor.map (p.unit.app ((tilde.functor R).obj N)) ≫
            moduleSpecΓFunctor.map ((Modules.pushforward (Spec.map f)).map
              ((Modules.pullback (Spec.map f)).map (tR.counit.app M))) ≫
            n.hom.app _ = _
        have hp := (p.unit.naturality (tR.counit.app M)).symm
        simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hp
        rw [← Functor.map_comp_assoc, hp, Functor.map_comp]
        have ht : tR.unit.app N ≫ moduleSpecΓFunctor.map (tR.counit.app M) = 𝟙 N :=
          tR.right_triangle_components M
        simp only [← Category.assoc, ht, Category.id_comp]
        exact (Equiv.apply_symm_apply (e.homEquiv _ _) _).symm
  rw [← step, Adjunction.homEquiv_unit]
  haveI : IsIso (tR.counit.app M) := ‹IsIso M.fromTildeΓ›
  infer_instance

private theorem ringFunctionsDescend {K B Y : Scheme.{u}} {l r : K ⟶ B} {q : B ⟶ Y}
    [EffectiveEpi q] (h : IsPullback l r q q) (s : Γ(B, ⊤))
    (hs : l.appTop s = r.appTop s) :
    ∃! t : Γ(Y, ⊤), q.appTop t = s := by
  let e {Z : Scheme.{u}} := AffineSpace.toSpecMvPolyIntEquiv (PUnit.{u + 1}) (X := Z)
  let f := e.symm (fun _ => s)
  have hf : l ≫ f = r ≫ f := by
    apply e.injective
    funext i
    rw [AffineSpace.toSpecMvPolyIntEquiv_comp, AffineSpace.toSpecMvPolyIntEquiv_comp]
    change l.appTop ((e f) i) = r.appTop ((e f) i)
    rw [Equiv.apply_symm_apply]
    exact hs
  have hdesc {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ B) (w : g₁ ≫ q = g₂ ≫ q) :
      g₁ ≫ f = g₂ ≫ f := by
    simpa only [← Category.assoc, h.lift_fst, h.lift_snd] using
      congrArg (fun j => h.lift g₁ g₂ w ≫ j) hf
  let m := EffectiveEpi.desc q f hdesc
  refine ⟨e m PUnit.unit, ?_, ?_⟩
  · change q.appTop ((e m) PUnit.unit) = s
    calc
      _ = e (q ≫ m) PUnit.unit := (AffineSpace.toSpecMvPolyIntEquiv_comp _ q m _).symm
      _ = e f PUnit.unit := congrArg (fun j => e j PUnit.unit) (EffectiveEpi.fac q f hdesc)
      _ = s := congrFun (e.apply_symm_apply _) _
  · intro t ht
    let m' := e.symm (fun _ => t)
    have hm' : q ≫ m' = f := by
      apply e.injective
      funext i
      rw [AffineSpace.toSpecMvPolyIntEquiv_comp]
      change q.appTop ((e m') i) = (e f) i
      dsimp only [m', f]
      simpa only [Equiv.apply_symm_apply] using ht
    have h' : m' = m := EffectiveEpi.uniq q f hdesc m' hm'
    have hh := congrArg (fun n => e n PUnit.unit) h'
    dsimp only [m'] at hh
    simpa only [Equiv.apply_symm_apply] using hh


private theorem restrictKernelPreimage {K B Y : Scheme.{u}} {l r : K ⟶ B} {q : B ⟶ Y}
    (h : IsPullback l r q q) (U : Y.Opens) :
    r ⁻¹ᵁ (q ⁻¹ᵁ U) = l ⁻¹ᵁ (q ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, h.w]

private theorem restrictKernel {K B Y : Scheme.{u}} {l r : K ⟶ B} {q : B ⟶ Y}
    (h : IsPullback l r q q) (U : Y.Opens) :
    IsPullback ((K.isoOfEq (restrictKernelPreimage h U)).hom ≫ l ∣_ (q ⁻¹ᵁ U))
      (r ∣_ (q ⁻¹ᵁ U)) (q ∣_ U) (q ∣_ U) := by
  let V := q ⁻¹ᵁ U
  let W := r ⁻¹ᵁ V
  let a := (K.isoOfEq (restrictKernelPreimage h U)).hom ≫ l ∣_ V
  let b := r ∣_ V
  let c := q ∣_ U
  have ha : a ≫ V.ι = W.ι ≫ l := by
    dsimp only [a]
    rw [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc]
  have hb : b ≫ V.ι = W.ι ≫ r := morphismRestrict_ι r V
  have hc : c ≫ U.ι = V.ι ≫ q := morphismRestrict_ι q U
  have h₁ : IsPullback (a ≫ V.ι) b q (c ≫ U.ι) := by
    rw [ha, hc]
    exact (isPullback_morphismRestrict r V).flip.paste_horiz h
  have hw : a ≫ c = b ≫ c := by
    apply (cancel_mono U.ι).mp
    calc
      (a ≫ c) ≫ U.ι = W.ι ≫ l ≫ q := by rw [Category.assoc, hc, ← Category.assoc, ha, Category.assoc]
      _ = W.ι ≫ r ≫ q := by rw [h.w]
      _ = (b ≫ c) ≫ U.ι := by rw [Category.assoc, hc, ← Category.assoc b, hb, Category.assoc]
  exact h₁.of_right hw (isPullback_morphismRestrict q U).flip

private theorem ringOpenDescend {K B Y : Scheme.{u}} {l r : K ⟶ B} {q : B ⟶ Y}
    [Flat q] [Surjective q] [LocallyOfFinitePresentation q] (h : IsPullback l r q q)
    (U : Y.Opens) (s : Γ((q ⁻¹ᵁ U).toScheme, ⊤))
    (hs : ((K.isoOfEq (restrictKernelPreimage h U)).hom ≫ l ∣_ (q ⁻¹ᵁ U)).appTop s =
      (r ∣_ (q ⁻¹ᵁ U)).appTop s) :
    ∃! t : Γ(U.toScheme, ⊤), (q ∣_ U).appTop t = s := by
  haveI : Flat (q ∣_ U) :=
    MorphismProperty.of_isPullback (P := @Flat) (isPullback_morphismRestrict q U).flip inferInstance
  haveI : Surjective (q ∣_ U) :=
    MorphismProperty.of_isPullback (P := @Surjective) (isPullback_morphismRestrict q U).flip inferInstance
  haveI : LocallyOfFinitePresentation (q ∣_ U) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
      (isPullback_morphismRestrict q U).flip inferInstance
  exact ringFunctionsDescend (restrictKernel h U) s hs

private theorem resLEAppTop {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) :
    (f.resLE U V h).appTop = U.topIso.hom ≫ f.appLE U V h ≫ V.topIso.inv :=
  f.resLE_app_top h

set_option maxHeartbeats 650000 in
private theorem ringSectionsDescend {K B Y : Scheme.{u}} {l r : K ⟶ B} {q : B ⟶ Y}
    [Flat q] [Surjective q] [LocallyOfFinitePresentation q] (h : IsPullback l r q q)
    (U : Y.Opens) (s : Γ(B, q ⁻¹ᵁ U))
    (hs : l.appLE (q ⁻¹ᵁ U) (r ⁻¹ᵁ (q ⁻¹ᵁ U)) (restrictKernelPreimage h U).le s =
      r.app (q ⁻¹ᵁ U) s) :
    ∃! t : Γ(Y, U), q.app U t = s := by
  let V := q ⁻¹ᵁ U
  let W := r ⁻¹ᵁ V
  have hl : (K.isoOfEq (restrictKernelPreimage h U)).hom ≫ l ∣_ V =
      l.resLE V W (restrictKernelPreimage h U).le := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_hom_ι_assoc, Scheme.Hom.resLE_comp_ι]
  have hr : r ∣_ V = r.resLE V W le_rfl := by simp [Scheme.Hom.resLE, W]
  have hq : q ∣_ U = q.resLE U V le_rfl := by simp [Scheme.Hom.resLE, V]
  have hs' : ((K.isoOfEq (restrictKernelPreimage h U)).hom ≫ l ∣_ V).appTop (V.topIso.inv s) =
      (r ∣_ V).appTop (V.topIso.inv s) := by
    have hl' := congrArg (fun j : W.toScheme ⟶ V.toScheme => j.appTop) hl
    have hr' := congrArg (fun j : W.toScheme ⟶ V.toScheme => j.appTop) hr
    change ((K.isoOfEq (restrictKernelPreimage h U)).hom ≫ l ∣_ V).appTop _ = (r ∣_ V).appTop _
    rw [hl', hr']
    simp only [resLEAppTop, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
    rw [r.appLE_eq_app (U := V)]
    exact congrArg (fun v => W.topIso.inv v) hs
  obtain ⟨t, ht, hu⟩ := ringOpenDescend h U (V.topIso.inv s) hs'
  have hq' (x : Γ(U.toScheme, ⊤)) :
      (q ∣_ U).appTop x = V.topIso.inv (q.app U (U.topIso.hom x)) := by
    have hq' := congrArg (fun j : V.toScheme ⟶ U.toScheme => j.appTop) hq
    rw [hq']
    rw [resLEAppTop q U V le_rfl, q.appLE_eq_app (U := U)]
    rfl
  refine ⟨U.topIso.hom t, ?_, ?_⟩
  · rw [hq'] at ht
    exact (ConcreteCategory.bijective_of_isIso V.topIso.inv).1 ht
  · intro z hz
    have he : (q ∣_ U).appTop (U.topIso.inv z) = V.topIso.inv s := by
      rw [hq', Iso.inv_hom_id_apply, hz]
    have hh := congrArg (fun v => U.topIso.hom v) (hu _ he)
    simpa only [Iso.inv_hom_id_apply] using hh

private noncomputable def unitMap {X Y : Scheme.{u}} (f : X ⟶ Y) :
    SheafOfModules.unit Y.ringCatSheaf ⟶
      (Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

private theorem preimageFinal {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (TopologicalSpace.Opens.map f.base).Final := by
  let F := (TopologicalSpace.Opens.map f.base)
  constructor
  intro U
  let t : StructuredArrow U F :=
    StructuredArrow.mk (Y := (⊤ : Y.Opens)) (homOfLE (by
      change U ≤ f ⁻¹ᵁ (⊤ : Y.Opens)
      simp))
  let ht : IsTerminal t := IsTerminal.ofUniqueHom (fun s =>
    StructuredArrow.homMk (homOfLE (le_top (a := s.right))) (Subsingleton.elim _ _))
    (fun _ _ => StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))
  exact isConnected_of_isTerminal (StructuredArrow U F) ht

private noncomputable def pullUnit {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  letI : (TopologicalSpace.Opens.map f.base).Final := preimageFinal f
  letI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Modules.pushforward f).IsRightAdjoint
  let φ := f.toRingCatSheafHom
  letI : (SheafOfModules.pushforward φ).IsRightAdjoint :=
    inferInstanceAs (Modules.pushforward f).IsRightAdjoint
  change (SheafOfModules.pullback φ).obj _ ≅ _
  have hi := SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
    (F := TopologicalSpace.Opens.map f.base) φ
  exact @asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit φ) hi

set_option maxHeartbeats 400000 in
private theorem pullUnit_transpose {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (pullUnit f).hom = unitMap f :=
  by
    letI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
      inferInstanceAs (Modules.pushforward f).IsRightAdjoint
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom

private theorem pullUnit_app_unit {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Modules.pullbackPushforwardAdjunction f).unit.app (SheafOfModules.unit Y.ringCatSheaf) ≫
      (Modules.pushforward f).map (pullUnit f).hom = unitMap f := by
  exact (Adjunction.homEquiv_unit (Modules.pullbackPushforwardAdjunction f) _ _ _).symm.trans
    (pullUnit_transpose f)

private noncomputable def unitArrow {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : X ⟶ Z) (h : f ≫ g = c) :
    (Modules.pushforward g).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶
      (Modules.pushforward c).obj (SheafOfModules.unit X.ringCatSheaf) :=
  (Modules.pushforward g).map (unitMap f) ≫
    (Modules.pushforwardComp f g).hom.app _ ≫ (Modules.pushforwardCongr h).hom.app _

private theorem unitArrow_apply {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (c : X ⟶ Z) (h : f ≫ g = c) (U : Z.Opens) (s : Γ(Y, g ⁻¹ᵁ U)) :
    ((unitArrow f g c h).app U) s =
      f.appLE (g ⁻¹ᵁ U) (c ⁻¹ᵁ U)
        ((congrArg (fun m : X ⟶ Z => m ⁻¹ᵁ U) h.symm).le) s := by
  subst c
  simp only [unitArrow, Scheme.Modules.Hom.comp_app, pushforward_map_app, pushforwardComp_hom_app_app,
    pushforwardCongr_hom_app_app, eqToHom_refl, Category.id_comp, Category.comp_id,
    Functor.map_id, Scheme.Hom.appLE_eq_app]
  rfl

private theorem unitForkCondition {K B Y : Scheme.{u}} {l r : K ⟶ B} {q : B ⟶ Y}
    (w : l ≫ q = r ≫ q) :
    unitMap q ≫ unitArrow l q (r ≫ q) w = unitMap q ≫ unitArrow r q (r ≫ q) rfl := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  change ((unitArrow l q (r ≫ q) w).app U) (q.app U x) =
    ((unitArrow r q (r ≫ q) rfl).app U) (q.app U x)
  rw [unitArrow_apply, unitArrow_apply]
  have hcomp (f : K ⟶ B) (d : K ⟶ Y) (hh : f ≫ q = d) :
      q.app U ≫ f.appLE (q ⁻¹ᵁ U) (d ⁻¹ᵁ U)
        ((congrArg (fun m : K ⟶ Y => m ⁻¹ᵁ U) hh.symm).le) = d.app U := by
    subst d
    exact (Scheme.Hom.comp_appLE f q U _ _).symm.trans ((f ≫ q).appLE_eq_app (U := U))
  exact congrArg (fun j : Γ(Y, U) ⟶ Γ(K, (r ≫ q) ⁻¹ᵁ U) => j x)
    ((hcomp l _ w).trans (hcomp r _ rfl).symm)

private noncomputable def unitDescent {K B Y : Scheme.{u}} {l r : K ⟶ B} {q : B ⟶ Y}
    [Flat q] [Surjective q] [LocallyOfFinitePresentation q] (h : IsPullback l r q q) :
    IsLimit (Fork.ofι (unitMap q) (unitForkCondition h.w)) := by
  let F := Modules.toPresheaf Y
  haveI : PreservesLimitsOfSize.{0, 0} F := preservesSmallestLimits_of_preservesLimits F
  haveI : ReflectsLimitsOfSize.{0, 0} F := reflectsLimits_of_reflectsIsomorphisms
  let c := Fork.ofι (unitMap q) (unitForkCondition h.w)
  have hr : ReflectsLimitsOfShape WalkingParallelPair F :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  have hrc : ReflectsLimit (parallelPair (unitArrow l q (r ≫ q) h.w)
      (unitArrow r q (r ≫ q) rfl)) F := @ReflectsLimitsOfShape.reflectsLimit
    _ _ _ _ _ _ F hr _
  change IsLimit c
  refine @isLimitOfReflects _ _ _ _ _ _ _ F c ?_ hrc
  apply evaluationJointlyReflectsLimits
  intro U
  let ev := (evaluation _ Ab).obj U
  change IsLimit ((F ⋙ ev).mapCone _)
  apply (isLimitMapConeForkEquiv (F ⋙ ev) (unitForkCondition h.w)).2
  let G := forget Ab.{u}
  haveI : PreservesLimitsOfSize.{0, 0} G := preservesSmallestLimits_of_preservesLimits G
  haveI : ReflectsLimitsOfSize.{0, 0} G := reflectsLimits_of_reflectsIsomorphisms
  refine isLimitOfIsLimitForkMap G _ ?_
  apply Types.typeEqualizerOfUnique
  intro s hs
  change ∃! t : Γ(Y, U.unop), q.app U.unop t = s
  apply ringSectionsDescend h U.unop s
  change ((unitArrow l q (r ≫ q) h.w).app U.unop) s =
    ((unitArrow r q (r ≫ q) rfl).app U.unop) s at hs
  have hleft := unitArrow_apply l q (r ≫ q) h.w U.unop s
  have hright := unitArrow_apply r q (r ≫ q) rfl U.unop s
  have happ := congrArg (fun j : Γ(B, q ⁻¹ᵁ U.unop) ⟶
      Γ(K, r ⁻¹ᵁ (q ⁻¹ᵁ U.unop)) => j s)
    (r.appLE_eq_app (U := q ⁻¹ᵁ U.unop))
  exact hleft.symm.trans (hs.trans (hright.trans happ))

private theorem orbitKernel {S : Scheme.{u}} {G F X C : Over S} [GrpObj G]
    {p : F ⟶ C} {r : RightAction G F} (hp : IsTorsor p r)
    {a : LeftAction G X} (Y : AssociatedSpace p r a) :
    IsPullback (orbitLeft r X).left (orbitRight F a).left Y.quotient Y.quotient := by
  let d := (fst F X).left
  let s := (snd F X).left
  let D := (fst (F ⊗ G) X).left
  let E := (snd (F ⊗ G) X).left
  let B := (fst F G).left
  let l := (orbitLeft r X).left
  let t := (orbitRight F a).left
  have hl₁ : l ≫ d = D ≫ r.act.left := by
    exact congrArg (fun m : ((F ⊗ G) ⊗ X) ⟶ F => m.left)
      (lift_fst (fst (F ⊗ G) X ≫ r.act) (snd (F ⊗ G) X))
  have hl₂ : l ≫ s = E := by
    exact congrArg (fun m : ((F ⊗ G) ⊗ X) ⟶ X => m.left)
      (lift_snd (fst (F ⊗ G) X ≫ r.act) (snd (F ⊗ G) X))
  have ht₁ : t ≫ d = D ≫ B := by
    exact congrArg (fun m : ((F ⊗ G) ⊗ X) ⟶ F => m.left)
      (lift_fst (fst (F ⊗ G) X ≫ fst F G)
        (lift (fst (F ⊗ G) X ≫ snd F G) (snd (F ⊗ G) X) ≫ a.act))
  refine ⟨⟨Y.orbit⟩, ⟨PullbackCone.isLimitAux' (PullbackCone.mk l t Y.orbit) ?_⟩⟩
  intro c
  have hc : (c.snd ≫ d) ≫ p.left = (c.fst ≫ d) ≫ p.left := by
    calc
      (c.snd ≫ d) ≫ p.left = (c.snd ≫ Y.quotient) ≫ Y.π := by
        simp only [Category.assoc, d, Y.cartesian.w]
      _ = (c.fst ≫ Y.quotient) ≫ Y.π := by rw [c.condition]
      _ = (c.fst ≫ d) ≫ p.left := by simp only [Category.assoc, d, Y.cartesian.w]
  let w := hp.2.2.2.lift (c.snd ≫ d) (c.fst ≫ d) hc
  have hw₁ : w ≫ B = c.snd ≫ d := hp.2.2.2.lift_fst _ _ _
  have hw₂ : w ≫ r.act.left = c.fst ≫ d := hp.2.2.2.lift_snd _ _ _
  have hws : w ≫ (F ⊗ G).hom = (c.fst ≫ s) ≫ X.hom := by
    calc
      w ≫ (F ⊗ G).hom = (w ≫ r.act.left) ≫ F.hom := by simp [r.act.w]
      _ = (c.fst ≫ s) ≫ X.hom := by
        simp only [hw₂, Category.assoc, d, s, (fst F X).w, (snd F X).w]
  let j := pullback.lift w (c.fst ≫ s) hws
  have hj₁ : j ≫ D = w := pullback.lift_fst _ _ _
  have hj₂ : j ≫ E = c.fst ≫ s := pullback.lift_snd _ _ _
  have hjl : j ≫ l = c.fst := by
    apply Over.tensorObj_ext
    · change (j ≫ l) ≫ d = c.fst ≫ d
      rw [Category.assoc, hl₁, ← Category.assoc, hj₁, hw₂]
    · change (j ≫ l) ≫ s = c.fst ≫ s
      rw [Category.assoc, hl₂, hj₂]
  have hjt : j ≫ t = c.snd := by
    apply Y.cartesian.hom_ext
    · change (j ≫ t) ≫ d = c.snd ≫ d
      rw [Category.assoc, ht₁, ← Category.assoc, hj₁, hw₁]
    · rw [Category.assoc, ← Y.orbit, ← Category.assoc, hjl, c.condition]
  refine ⟨j, hjl, hjt, ?_⟩
  intro m hml hmt
  change c.pt ⟶ ((F ⊗ G) ⊗ X).left at m
  change m ≫ l = c.fst at hml
  change m ≫ t = c.snd at hmt
  apply Over.tensorObj_ext
  · change m ≫ D = j ≫ D
    rw [hj₁]
    apply hp.2.2.2.hom_ext
    · change (m ≫ D) ≫ B = w ≫ B
      rw [hw₁, ← hmt]
      simp only [Category.assoc, ht₁]
    · rw [hw₂, ← hml]
      simp only [Category.assoc, hl₁]
  · change m ≫ E = j ≫ E
    rw [hj₂, ← hml]
    simp only [Category.assoc, hl₂]










private noncomputable def reindex {A B D : Scheme.{u}} (f : A ⟶ B) (b : B ⟶ D)
    (c : A ⟶ D) (h : f ≫ b = c) {N : D.Modules} {M : B.Modules}
    (s : (Modules.pullback b).obj N ⟶ M) :
    (Modules.pullback c).obj N ⟶ (Modules.pullback f).obj M :=
  ((Modules.pullbackCongr h.symm).app N).hom ≫
    ((Modules.pullbackComp f b).app N).inv ≫ (Modules.pullback f).map s

private noncomputable def restrictAlong {A B D : Scheme.{u}} (f : A ⟶ B) (b : B ⟶ D)
    (c : A ⟶ D) (h : f ≫ b = c) (M : B.Modules) :
    (Modules.pushforward b).obj M ⟶ (Modules.pushforward c).obj ((Modules.pullback f).obj M) :=
  (Modules.pullbackPushforwardAdjunction c).homEquiv _ _
    (reindex f b c h ((Modules.pullbackPushforwardAdjunction b).counit.app M))

private theorem reindex_postcomp {A B D : Scheme.{u}} (f : A ⟶ B) (b : B ⟶ D)
    (c : A ⟶ D) (h : f ≫ b = c) {N : D.Modules} {M K : B.Modules}
    (s : (Modules.pullback b).obj N ⟶ M) (g : M ⟶ K) :
    reindex f b c h (s ≫ g) = reindex f b c h s ≫ (Modules.pullback f).map g := by
  simp only [reindex, Functor.map_comp, Category.assoc]

private theorem restrictAlong_transpose {A B D : Scheme.{u}} (f : A ⟶ B) (b : B ⟶ D)
    (c : A ⟶ D) (h : f ≫ b = c) {N : D.Modules} {M : B.Modules}
    (s : N ⟶ (Modules.pushforward b).obj M) :
    ((Modules.pullbackPushforwardAdjunction c).homEquiv _ _).symm
      (s ≫ restrictAlong f b c h M) =
    reindex f b c h (((Modules.pullbackPushforwardAdjunction b).homEquiv _ _).symm s) := by
  subst c
  rw [restrictAlong, Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
    Adjunction.homEquiv_counit]
  simp only [reindex, Iso.app_hom, Iso.app_inv, Modules.pullbackCongr, eqToIso_refl,
    Iso.refl_hom, NatTrans.id_app, Category.id_comp, Functor.map_comp, Category.assoc]
  have he := (Modules.pullbackComp f b).inv.naturality_assoc s
    ((Modules.pullback f).map ((Modules.pullbackPushforwardAdjunction b).counit.app M))
  exact he

private theorem reindex_twice {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (b : C ⟶ D) (c : B ⟶ D) (d : A ⟶ D) (hc : g ≫ b = c) (hd : f ≫ c = d)
    {N : D.Modules} {M : C.Modules} (s : (Modules.pullback b).obj N ⟶ M) :
    reindex f c d hd (reindex g b c hc s) ≫ ((Modules.pullbackComp f g).app M).hom =
      reindex (f ≫ g) b d ((Category.assoc f g b).trans
        ((congrArg (fun j => f ≫ j) hc).trans hd)) s := by
  subst c
  subst d
  have h := congrArg (fun t => t.app N) (Modules.pseudofunctor_associativity f g b)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, Category.comp_id, eqToIso.hom, eqToHom_app, eqToHom_refl, NatTrans.id_app] at h
  dsimp only [reindex, Iso.app_hom, Iso.app_inv]
  simp only [Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    Functor.map_comp, Category.assoc]
  rw [show (Modules.pullback f).map ((Modules.pullback g).map s) ≫
      (Modules.pullbackComp f g).hom.app M =
      (Modules.pullbackComp f g).hom.app ((Modules.pullback b).obj N) ≫
        (Modules.pullback (f ≫ g)).map s from (Modules.pullbackComp f g).hom.naturality s]
  have hh := congrArg (fun t => t ≫ (Modules.pullbackComp (f ≫ g) b).inv.app N ≫
    (Modules.pullback (f ≫ g)).map s) h
  simpa only [Category.assoc, Iso.hom_inv_id_app_assoc, Category.id_comp, eqToIso.hom, eqToHom_app] using hh


private theorem reindex_adjoint {A B D : Scheme.{u}} (f : A ⟶ B) (b : B ⟶ D)
    {N : D.Modules} {M : A.Modules} (s : (Modules.pullback f).obj ((Modules.pullback b).obj N) ⟶ M) :
    (Modules.pullbackPushforwardAdjunction (f ≫ b)).homEquiv _ _
      (((Modules.pullbackComp f b).app N).inv ≫ s) =
      (Modules.pullbackPushforwardAdjunction b).homEquiv _ _
        ((Modules.pullbackPushforwardAdjunction f).homEquiv _ _ s) ≫
        (Modules.pushforwardComp f b).hom.app M := by
  let j := Modules.pullbackPushforwardAdjunction (f ≫ b)
  let i := (Modules.pullbackPushforwardAdjunction b).comp (Modules.pullbackPushforwardAdjunction f)
  have hi := congrFun (congrArg DFunLike.coe
    (congrFun (congrFun (Adjunction.comp_homEquiv
      (Modules.pullbackPushforwardAdjunction b) (Modules.pullbackPushforwardAdjunction f)) N) M)) s
  have hi' : i.homEquiv N M s =
      (Modules.pullbackPushforwardAdjunction b).homEquiv _ _
        ((Modules.pullbackPushforwardAdjunction f).homEquiv _ _ s) := hi
  rw [← hi']
  apply (j.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc]
  let v := i.homEquiv N M s
  have h := conjugateEquiv_counit i j (Modules.pullbackComp f b).inv M
  rw [Modules.conjugateEquiv_pullbackComp_inv] at h
  have h' : (Modules.pullback (f ≫ b)).map ((Modules.pushforwardComp f b).hom.app M) ≫
      j.counit.app M = (Modules.pullbackComp f b).inv.app
        ((Modules.pushforward f ⋙ Modules.pushforward b).obj M) ≫ i.counit.app M := h
  have hv : (Modules.pullback b ⋙ Modules.pullback f).map v ≫ i.counit.app M = s :=
    (i.homEquiv_counit N M v).symm.trans ((i.homEquiv N M).symm_apply_apply s)
  have hn := (Modules.pullbackComp f b).inv.naturality_assoc v (i.counit.app M)
  calc
    _ = (Modules.pullbackComp f b).inv.app N ≫
          (Modules.pullback b ⋙ Modules.pullback f).map v ≫ i.counit.app M := by rw [hv]; rfl
    _ = (Modules.pullback (f ≫ b)).map v ≫
          (Modules.pullbackComp f b).inv.app
            ((Modules.pushforward f ⋙ Modules.pushforward b).obj M) ≫ i.counit.app M := hn.symm
    _ = _ := congrArg (fun w => (Modules.pullback (f ≫ b)).map v ≫ w) h'.symm


private theorem pullbackCongr_app_eqToHom {A B : Scheme.{u}} {f g : A ⟶ B}
    (h : f = g) (N : B.Modules) :
    ((Modules.pullbackCongr h).app N).hom =
      eqToHom (congrArg (fun m => (Modules.pullback m).obj N) h) := by
  subst g
  simp [Modules.pullbackCongr]

private theorem pullbackCongr_trans_app {A B : Scheme.{u}} {f g h : A ⟶ B}
    (w : f = g) (v : g = h) (N : B.Modules) :
    ((Modules.pullbackCongr w).app N).hom ≫ ((Modules.pullbackCongr v).app N).hom =
      ((Modules.pullbackCongr (w.trans v)).app N).hom := by
  subst g
  subst h
  simp [Modules.pullbackCongr]

private theorem evaluate_reindex {S : Scheme.{u}} {F X B T : Over S}
    (o : T ⟶ B) (f : B ⟶ F) (x : B ⟶ X) (L : X.left.Modules) :
    reindex o.left f.left (o ≫ f).left rfl (evaluate f x L) ≫
      ((Modules.pullbackComp o.left x.left).app L).hom = evaluate (o ≫ f) (o ≫ x) L := by
  let V := (Modules.pushforward X.hom).obj L
  let c := f.left ≫ F.hom
  let d := o.left ≫ c
  let q := ((Modules.pullbackPushforwardAdjunction X.hom).counit.app L)
  have h₂ := reindex_twice o.left x.left X.hom c d (x.w.trans f.w.symm) rfl q
  have h₃ : reindex o.left f.left (o ≫ f).left rfl
      (((Modules.pullbackComp f.left F.hom).app V).hom) =
    ((Modules.pullbackComp (o ≫ f).left F.hom).app V).hom ≫
      ((Modules.pullbackCongr (Category.assoc o.left f.left F.hom)).app V).hom ≫
      ((Modules.pullbackComp o.left c).app V).inv := by
    let A := (Modules.pullback o.left).mapIso ((Modules.pullbackComp f.left F.hom).app V)
    let B := (Modules.pullbackComp o.left c).app V
    let C := (Modules.pullbackComp o.left f.left).app ((Modules.pullback F.hom).obj V)
    let D := (Modules.pullbackComp (o ≫ f).left F.hom).app V
    let E := (Modules.pullbackCongr (Category.assoc o.left f.left F.hom).symm).app V
    have h := congrArg (fun t => t.app V)
      (Modules.pseudofunctor_associativity o.left f.left F.hom)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Category.id_comp, Category.comp_id,
      eqToHom_app] at h
    have h' : B.inv ≫ A.inv ≫ C.hom ≫ D.hom = E.hom := by
      rw [pullbackCongr_app_eqToHom]
      exact h
    have hE : E.inv = ((Modules.pullbackCongr (Category.assoc o.left f.left F.hom)).app V).hom := by
      have he {A' : Scheme.{u}} {i j : A' ⟶ S} (w : i = j) :
          ((Modules.pullbackCongr w.symm).app V).inv =
            ((Modules.pullbackCongr w).app V).hom := by
        subst j
        rfl
      exact he _
    have h0 : ((Modules.pullbackCongr (rfl : (o ≫ f).left = o.left ≫ f.left)).app
        ((Modules.pullback F.hom).obj V)).hom = 𝟙 _ := rfl
    rw [reindex, h0, Category.id_comp]
    change C.inv ≫ A.hom = D.hom ≫ _ ≫ B.inv
    rw [← hE]
    apply (cancel_mono (A.inv ≫ C.hom ≫ D.hom)).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
    rw [h', Iso.inv_hom_id, Category.comp_id]
  change reindex o.left f.left (o ≫ f).left rfl
      (((Modules.pullbackComp f.left F.hom).app V).hom ≫
        reindex x.left X.hom c (x.w.trans f.w.symm) q) ≫ _ = _
  rw [reindex_postcomp, h₃]
  simp only [Category.assoc]
  change _ ≫ _ ≫ (reindex o.left c d rfl
    (reindex x.left X.hom c (x.w.trans f.w.symm) q) ≫
      ((Modules.pullbackComp o.left x.left).app L).hom) = _
  have h₂' : reindex o.left c d rfl (reindex x.left X.hom c
      (x.w.trans f.w.symm) q) ≫ ((Modules.pullbackComp o.left x.left).app L).hom =
      reindex (o.left ≫ x.left) X.hom d
        ((Category.assoc o.left x.left X.hom).trans
          (congrArg (fun j => o.left ≫ j) (x.w.trans f.w.symm))) q := h₂
  rw [h₂']
  change _ ≫ _ ≫
      (((Modules.pullbackCongr _).app V).hom ≫
        ((Modules.pullbackComp (o.left ≫ x.left) X.hom).app V).inv ≫
          (Modules.pullback (o.left ≫ x.left)).map q) = _
  rw [← Category.assoc (f := ((Modules.pullbackCongr (Category.assoc o.left f.left F.hom)).app V).hom),
    pullbackCongr_trans_app]
  rfl



private theorem evaluatedRestriction_comp {S : Scheme.{u}} {F X C T : Over S}
    (p : F ⟶ C) (f : T ⟶ F) (x : T ⟶ X) (L : X.left.Modules)
    {N : T.left.Modules} (identify : (Modules.pullback x.left).obj L ⟶ N) :
    evaluatedRestriction p f x L (f.left ≫ p.left) rfl identify =
      (Modules.pushforward p.left).map
        ((Modules.pullbackPushforwardAdjunction f.left).homEquiv _ _
          (evaluate f x L ≫ identify)) ≫
      (Modules.pushforwardComp f.left p.left).hom.app N := by
  dsimp only [evaluatedRestriction]
  simp only [Modules.pullbackCongr, eqToIso_refl, Iso.app_hom, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  rw [reindex_adjoint]
  rw [Adjunction.homEquiv_naturality_left]
  rw [Adjunction.homEquiv_naturality_right]
  let W := (Modules.pullback F.hom).obj ((Modules.pushforward X.hom).obj L)
  let a := Modules.pullbackPushforwardAdjunction p.left
  have h : a.homEquiv _ _ (a.counit.app W) = 𝟙 _ := by
    apply (a.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    exact (a.homEquiv_symm_id W).symm
  rw [h, Category.id_comp] <;> rfl

private theorem evaluatedRestriction_isIso {S : Scheme.{u}} {F X C T : Over S}
    (p : F ⟶ C) (f : T ⟶ F) (x : T ⟶ X) (L : X.left.Modules) (b : T.left ⟶ C.left)
    (hb : f.left ≫ p.left = b) {N : T.left.Modules}
    (i : (Modules.pullback x.left).obj L ≅ N)
    [IsIso ((Modules.pullbackPushforwardAdjunction f.left).homEquiv _ _ (evaluate f x L))] :
    IsIso (evaluatedRestriction p f x L b hb i.hom) := by
  subst b
  rw [evaluatedRestriction_comp, Adjunction.homEquiv_naturality_right]
  infer_instance

private theorem evaluatedRestriction_congr {S : Scheme.{u}} {F X C T : Over S}
    (p : F ⟶ C) {f f' : T ⟶ F} {x x' : T ⟶ X} (hf : f = f') (hx : x = x')
    (L : X.left.Modules) (b : T.left ⟶ C.left)
    (hb : f.left ≫ p.left = b) (hb' : f'.left ≫ p.left = b)
    {N : T.left.Modules} (s : (Modules.pullback x.left).obj L ⟶ N) :
    evaluatedRestriction p f x L b hb s = evaluatedRestriction p f' x' L b hb'
      (((Modules.pullbackCongr (congrArg (fun j : T ⟶ X => j.left) hx)).app L).inv ≫ s) := by
  subst f'
  subst x'
  simp [Modules.pullbackCongr]

private theorem evaluatedRestriction_def {S : Scheme.{u}} {F X C T : Over S}
    (p : F ⟶ C) (f : T ⟶ F) (x : T ⟶ X) (L : X.left.Modules)
    (b : T.left ⟶ C.left) (hb : f.left ≫ p.left = b) {N : T.left.Modules}
    (s : (Modules.pullback x.left).obj L ⟶ N) :
    evaluatedRestriction p f x L b hb s =
      (Modules.pullbackPushforwardAdjunction b).homEquiv _ _
        ((reindex f.left p.left b hb ((Modules.pullbackPushforwardAdjunction p.left).counit.app _)
          ≫ evaluate f x L) ≫ s) := by
  dsimp only [evaluatedRestriction, reindex]
  simp only [Category.assoc]

private theorem evaluatedRestriction_reindex {S : Scheme.{u}} {F X C B T : Over S}
    (p : F ⟶ C) (o : T ⟶ B) (f : B ⟶ F) (x : B ⟶ X) (L : X.left.Modules)
    (b : B.left ⟶ C.left) (c : T.left ⟶ C.left) (hb : f.left ≫ p.left = b)
    (ho : o.left ≫ b = c)
    {N : B.left.Modules} {P : T.left.Modules} (s : (Modules.pullback x.left).obj L ⟶ N)
    (t : (Modules.pullback o.left).obj N ⟶ P) :
    evaluatedRestriction p f x L b hb s ≫ restrictAlong o.left b c ho N ≫
        (Modules.pushforward c).map t =
      evaluatedRestriction p (o ≫ f) (o ≫ x) L c
        ((Category.assoc o.left f.left p.left).trans ((congrArg (fun j => o.left ≫ j) hb).trans ho))
        (((Modules.pullbackComp o.left x.left).app L).inv ≫
          (Modules.pullback o.left).map s ≫ t) := by
  let W := (Modules.pullback F.hom).obj ((Modules.pushforward X.hom).obj L)
  let eps := (Modules.pullbackPushforwardAdjunction p.left).counit.app W
  apply ((Modules.pullbackPushforwardAdjunction c).homEquiv _ _).symm.injective
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm, restrictAlong_transpose]
  rw [evaluatedRestriction_def, evaluatedRestriction_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  let v := reindex f.left p.left b hb eps
  let e := evaluate f x L
  let a := (Modules.pullbackComp o.left f.left).app W
  let d := (Modules.pullbackComp o.left x.left).app L
  let Pₒ := Modules.pullback o.left
  have ht := reindex_twice o.left f.left p.left b c hb ho eps
  have he := evaluate_reindex o f x L
  change reindex o.left b c ho ((v ≫ e) ≫ s) ≫ t =
    (reindex (o.left ≫ f.left) p.left c
      ((Category.assoc o.left f.left p.left).trans ((congrArg (fun j => o.left ≫ j) hb).trans ho))
      eps ≫ evaluate (o ≫ f) (o ≫ x) L) ≫ (d.inv ≫ Pₒ.map s ≫ t)
  rw [reindex_postcomp, reindex_postcomp, ← ht, ← he]
  have he' : reindex o.left f.left (o ≫ f).left rfl e = a.inv ≫ Pₒ.map e := by
    simp only [reindex, Modules.pullbackCongr, eqToIso_refl, Iso.app_hom, Iso.refl_hom,
      NatTrans.id_app, Category.id_comp]
    rfl
  rw [he']
  change ((reindex o.left b c ho v ≫ Pₒ.map e) ≫ Pₒ.map s) ≫ t =
    ((reindex o.left b c ho v ≫ a.hom) ≫ (a.inv ≫ Pₒ.map e) ≫ d.hom) ≫
      d.inv ≫ Pₒ.map s ≫ t
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem evaluatedRestriction_postcomp {S : Scheme.{u}} {F X C T : Over S}
    (p : F ⟶ C) (f : T ⟶ F) (x : T ⟶ X) (L : X.left.Modules) (b : T.left ⟶ C.left)
    (hb : f.left ≫ p.left = b) {N P : T.left.Modules}
    (s : (Modules.pullback x.left).obj L ⟶ N) (t : N ⟶ P) :
    evaluatedRestriction p f x L b hb s ≫ (Modules.pushforward b).map t =
      evaluatedRestriction p f x L b hb (s ≫ t) := by
  dsimp only [evaluatedRestriction]
  rw [← Adjunction.homEquiv_naturality_right]
  simp only [Category.assoc]

private theorem evaluatedRestriction_transport {S : Scheme.{u}} {F X C T : Over S}
    (p : F ⟶ C) (f : T ⟶ F) (x : T ⟶ X) (L : X.left.Modules) (b c : T.left ⟶ C.left)
    (hb : f.left ≫ p.left = b) (h : b = c) {N : T.left.Modules}
    (s : (Modules.pullback x.left).obj L ⟶ N) :
    evaluatedRestriction p f x L b hb s ≫ (Modules.pushforwardCongr h).hom.app N =
      evaluatedRestriction p f x L c (hb.trans h) s := by
  subst c
  have he : (Modules.pushforwardCongr (rfl : b = b)).hom.app N = 𝟙 _ := by
    ext U : 1
    simp
  rw [he, Category.comp_id]

private noncomputable def bc {P X T S : Scheme.{u}} {p : P ⟶ T} {q : P ⟶ X}
    {f : T ⟶ S} {x : X ⟶ S} (w : p ≫ f = q ≫ x) (M : X.Modules) :
    (Modules.pullback f).obj ((Modules.pushforward x).obj M) ⟶
      (Modules.pushforward p).obj ((Modules.pullback q).obj M) :=
  let N := (Modules.pushforward x).obj M
  let eps : (Modules.pullback x).obj N ⟶ M :=
    (Modules.pullbackPushforwardAdjunction x).counit.app M
  (Modules.pullbackPushforwardAdjunction p).homEquiv _ _
    ((Modules.pullbackComp p f).hom.app N ≫
      (Modules.pullbackCongr w).hom.app N ≫
      (Modules.pullbackComp q x).inv.app N ≫ (Modules.pullback q).map eps)

private theorem adjoint_congr {A B : Scheme.{u}} {b c : A ⟶ B} (h : b = c)
    {N : B.Modules} {M : A.Modules} (s : (Modules.pullback c).obj N ⟶ M) :
    (Modules.pullbackPushforwardAdjunction b).homEquiv _ _
      ((Modules.pullbackCongr h).hom.app N ≫ s) =
    (Modules.pullbackPushforwardAdjunction c).homEquiv _ _ s ≫
      (Modules.pushforwardCongr h.symm).hom.app M := by
  subst c
  have he : (Modules.pushforwardCongr (rfl : b = b)).hom.app M = 𝟙 _ := by
    apply Modules.hom_ext
    intro U
    simp
  rw [he, Category.comp_id]
  simp only [Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]

private theorem adjoint_eps {A B C : Scheme.{u}} (q : A ⟶ B) (x : B ⟶ C) (M : B.Modules) :
    (Modules.pullbackPushforwardAdjunction x).homEquiv _ _
      ((Modules.pullbackPushforwardAdjunction q).homEquiv _ _
        ((Modules.pullback q).map ((Modules.pullbackPushforwardAdjunction x).counit.app M))) =
    (Modules.pushforward x).map ((Modules.pullbackPushforwardAdjunction q).unit.app M) := by
  let a := Modules.pullbackPushforwardAdjunction x
  let b := Modules.pullbackPushforwardAdjunction q
  have h : a.homEquiv _ _ (a.counit.app M) = 𝟙 _ := by
    apply (a.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply]
    exact (a.homEquiv_symm_id M).symm
  have hh : b.homEquiv _ _ ((Modules.pullback q).map (a.counit.app M)) =
      a.counit.app M ≫ b.unit.app M := by
    have hw := b.homEquiv_naturality_left (a.counit.app M)
      (𝟙 ((Modules.pullback q).obj M))
    exact hw.trans (congrArg (fun j => a.counit.app M ≫ j) (b.homEquiv_id M))
  calc
    _ = a.homEquiv ((Modules.pushforward x).obj M)
          ((Modules.pushforward q).obj ((Modules.pullback q).obj M))
          (a.counit.app M ≫ b.unit.app M) :=
      congrArg (a.homEquiv ((Modules.pushforward x).obj M)
        ((Modules.pushforward q).obj ((Modules.pullback q).obj M))) hh
    _ = _ := by
      rw [Adjunction.homEquiv_naturality_right, h, Category.id_comp]

private theorem bcAdjoint {P X T S : Scheme.{u}} {p : P ⟶ T} {q : P ⟶ X}
    {f : T ⟶ S} {x : X ⟶ S} (w : p ≫ f = q ≫ x) (M : X.Modules) :
    (Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (bc w M) =
      (Modules.pushforward x).map ((Modules.pullbackPushforwardAdjunction q).unit.app M) ≫
        (Modules.pushforwardComp q x).hom.app _ ≫ (Modules.pushforwardCongr w.symm).hom.app _ ≫
          (Modules.pushforwardComp p f).inv.app _ := by
  let N := (Modules.pushforward x).obj M
  let eps : (Modules.pullback x).obj N ⟶ M :=
    (Modules.pullbackPushforwardAdjunction x).counit.app M
  let s := (Modules.pullbackComp q x).inv.app N ≫ (Modules.pullback q).map eps
  let a := (Modules.pullbackCongr w).hom.app N
  rw [← cancel_mono ((Modules.pushforwardComp p f).hom.app ((Modules.pullback q).obj M))]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  have h := reindex_adjoint p f ((Modules.pullbackComp p f).hom.app N ≫ a ≫ s)
  change _ = (Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (bc w M) ≫ _ at h
  have hc : (Modules.pullbackComp p f).inv.app N ≫
      (Modules.pullbackComp p f).hom.app N ≫ a ≫ s = a ≫ s :=
    Iso.inv_hom_id_app_assoc _ _ _
  have hh : (Modules.pullbackPushforwardAdjunction (p ≫ f)).homEquiv
      N ((Modules.pullback q).obj M) (a ≫ s) =
      (Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (bc w M) ≫
        (Modules.pushforwardComp p f).hom.app _ :=
    (congrArg ((Modules.pullbackPushforwardAdjunction (p ≫ f)).homEquiv
      N ((Modules.pullback q).obj M)) hc).symm.trans h
  rw [← hh]
  change (Modules.pullbackPushforwardAdjunction (p ≫ f)).homEquiv _ _
      ((Modules.pullbackCongr w).hom.app N ≫
        ((Modules.pullbackComp q x).inv.app N ≫ (Modules.pullback q).map eps)) = _
  rw [adjoint_congr w]
  have hs := reindex_adjoint q x ((Modules.pullback q).map eps)
  change (Modules.pullbackPushforwardAdjunction (q ≫ x)).homEquiv N
      ((Modules.pullback q).obj M) s = _ at hs
  change ((Modules.pullbackPushforwardAdjunction (q ≫ x)).homEquiv N
      ((Modules.pullback q).obj M) s) ≫ _ = _
  rw [hs]
  have ha := adjoint_eps q x M
  change (Modules.pullbackPushforwardAdjunction x).homEquiv N _
      ((Modules.pullbackPushforwardAdjunction q).homEquiv _ _ ((Modules.pullback q).map eps))
      = _ at ha
  rw [ha, Category.assoc]

private theorem restrictUnit_isIso_app {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f]
    (M : B.Modules) {U : B.Opens} (hU : U ≤ f.opensRange) :
    IsIso (((Modules.restrictAdjunction f).unit.app M).app U) := by
  have he : f ''ᵁ (f ⁻¹ᵁ U) = U :=
    (f.image_preimage_eq_opensRange_inf U).trans (inf_eq_right.mpr hU)
  have hd : homOfLE (f.image_preimage_le U) = eqToHom he := Subsingleton.elim _ _
  rw [Modules.restrictAdjunction_unit_app_app, hd]
  exact ((M.presheaf.mapIso ((eqToIso he).op)).isIso_hom)

private theorem unit_toRestrict {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f]
    (M : B.Modules) :
    (Modules.pullbackPushforwardAdjunction f).unit.app M ≫
      (Modules.pushforward f).map ((Modules.restrictFunctorIsoPullback f).inv.app M) =
      (Modules.restrictAdjunction f).unit.app M := by
  rw [← cancel_mono ((Modules.pushforward f).map ((Modules.restrictFunctorIsoPullback f).hom.app M))]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id,
    Category.comp_id]
  exact (Adjunction.unit_leftAdjointUniq_hom_app
    (Modules.restrictAdjunction f) (Modules.pullbackPushforwardAdjunction f) M).symm

private theorem restrict_transpose {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f]
    {M : B.Modules} {N : A.Modules} (g : (Modules.pullback f).obj M ⟶ N) :
    (Modules.restrictAdjunction f).homEquiv _ _
      ((Modules.restrictFunctorIsoPullback f).hom.app M ≫ g) =
      (Modules.pullbackPushforwardAdjunction f).homEquiv _ _ g := by
  rw [Adjunction.homEquiv_naturality_right]
  rw [show (Modules.restrictAdjunction f).homEquiv M _
      ((Modules.restrictFunctorIsoPullback f).hom.app M) =
      (Modules.pullbackPushforwardAdjunction f).unit.app M from
    Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ M]
  exact (Adjunction.homEquiv_unit _ _ _ _).symm

private theorem bc_open {P X T S : Scheme.{u}} {p : P ⟶ T} {q : P ⟶ X}
    {f : T ⟶ S} {x : X ⟶ S} (h : IsPullback p q f x)
    [IsOpenImmersion f] [IsOpenImmersion q] (M : X.Modules) :
    IsIso (bc h.w M) := by
  let N := (Modules.pushforward x).obj M
  let e := Modules.restrictFunctorIsoPullback f
  let e' := Modules.restrictFunctorIsoPullback q
  let J := (Modules.pushforwardComp q x) ≪≫ (Modules.pushforwardCongr h.w.symm) ≪≫
    (Modules.pushforwardComp p f).symm
  let a := Modules.restrictAdjunction f
  let v := (Modules.pushforward p).map (e'.inv.app M)
  let g := e.hom.app N ≫ bc h.w M ≫ v
  have hg : a.homEquiv _ _ g =
      (Modules.pushforward x).map ((Modules.restrictAdjunction q).unit.app M) ≫ J.hom.app _ := by
    change a.homEquiv N _ ((e.hom.app N ≫ bc h.w M) ≫ v) = _
    rw [Adjunction.homEquiv_naturality_right, restrict_transpose, bcAdjoint]
    change ((Modules.pushforward x).map ((Modules.pullbackPushforwardAdjunction q).unit.app M) ≫
        J.hom.app ((Modules.pullback q).obj M)) ≫
        (Modules.pushforward p ⋙ Modules.pushforward f).map (e'.inv.app M) = _
    rw [Category.assoc, ← J.hom.naturality]
    change (Modules.pushforward x).map ((Modules.pullbackPushforwardAdjunction q).unit.app M) ≫
        (Modules.pushforward x).map ((Modules.pushforward q).map (e'.inv.app M)) ≫
        J.hom.app ((Modules.restrictFunctor q).obj M) = _
    rw [← Functor.map_comp_assoc, unit_toRestrict]
  haveI : IsIso g := by
    apply Modules.Hom.isIso_iff_isIso_app.mpr
    intro V
    let U := f ''ᵁ V
    have hfU : U ≤ f.opensRange := f.image_le_opensRange V
    have hxU : x ⁻¹ᵁ U ≤ q.opensRange := by
      have he := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback h (⊤ : T.Opens)
      rw [TopologicalSpace.Opens.map_top, q.image_top_eq_opensRange, f.image_top_eq_opensRange] at he
      exact ((TopologicalSpace.Opens.map x.base).monotone hfU).trans he.ge
    rw [Adjunction.homEquiv_unit] at hg
    have hadd := congrArg (fun j => j.app U) hg
    simp only [Modules.Hom.comp_app, Modules.pushforward_map_app] at hadd
    let aU := ((Modules.restrictAdjunction f).unit.app N).app U
    let bU := ((Modules.restrictAdjunction q).unit.app M).app (x ⁻¹ᵁ U)
    haveI : IsIso aU := restrictUnit_isIso_app f N hfU
    haveI : IsIso bU := restrictUnit_isIso_app q M hxU
    have hc : IsIso (aU ≫ g.app (f ⁻¹ᵁ U)) := by
      rw [show aU ≫ g.app (f ⁻¹ᵁ U) = bU ≫ (J.hom.app ((Modules.restrictFunctor q).obj M)).app U from hadd]
      have hj : IsIso ((J.hom.app ((Modules.restrictFunctor q).obj M)).app U) :=
        Modules.Hom.isIso_iff_isIso_app.mp (J.app ((Modules.restrictFunctor q).obj M)).isIso_hom U
      exact IsIso.comp_isIso' (f := bU) (h := (J.hom.app ((Modules.restrictFunctor q).obj M)).app U)
        (restrictUnit_isIso_app q M hxU) hj
    have hh := (isIso_comp_left_iff aU (g.app (f ⁻¹ᵁ U))).mp hc
    have he : f ⁻¹ᵁ U = V := f.preimage_image_eq V
    exact Eq.ndrec (motive := fun W : T.Opens => IsIso (g.app W)) hh he
  haveI : IsIso (bc h.w M ≫ v) := (isIso_comp_left_iff _ _).mp (show IsIso g from inferInstance)
  exact (isIso_comp_right_iff _ v).mp inferInstance

private theorem projectiveProperties {k : Type u} [Field k] {X : Over (Spec (.of k))}
    (h : IsProjectiveVariety X) : IsSeparated X.hom ∧ CompactSpace X.left := by
  obtain ⟨_, n, i, hi, eq⟩ := h
  letI : IsClosedImmersion i := hi
  let R := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  letI : GradedAlgebra R := MvPolynomial.gradedAlgebra
  letI : IsScalarTower k (R 0) (MvPolynomial (Fin (n + 1)) k) :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := R 0) (A := MvPolynomial (Fin (n + 1)) k)
      (fun _ => rfl)
  letI : Algebra.FiniteType (R 0) (MvPolynomial (Fin (n + 1)) k) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (R 0) _
  have hsep : IsSeparated (projectiveSpaceMap k n) := by
    change IsSeparated (Proj.toSpecZero R ≫ Spec.map (CommRingCat.ofHom (algebraMap k (R 0))))
    infer_instance
  have hqc : QuasiCompact (projectiveSpaceMap k n) := by
    change QuasiCompact (Proj.toSpecZero R ≫ Spec.map (CommRingCat.ofHom (algebraMap k (R 0))))
    infer_instance
  refine ⟨?_, ?_⟩
  · rw [← eq]
    infer_instance
  · haveI : QuasiCompact X.hom := by
      rw [← eq]
      infer_instance
    exact QuasiCompact.compactSpace_of_compactSpace X.hom

private noncomputable def openPullUnit {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f] :
    (Modules.pullback f).obj (SheafOfModules.unit B.ringCatSheaf) ≅
      SheafOfModules.unit A.ringCatSheaf :=
  (Modules.restrictFunctorIsoPullback f).symm.app _ ≪≫ Modules.restrictUnitIso f

private theorem subopenTrivial {X : Scheme.{u}} {L : X.Modules} {U V : X.Opens}
    (h : V ≤ U)
    (i : (Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    Nonempty ((Modules.pullback V.ι).obj L ≅ SheafOfModules.unit V.toScheme.ringCatSheaf) := by
  let f := X.homOfLE h
  let e : f ≫ U.ι = V.ι := X.homOfLE_ι h
  exact ⟨(Modules.pullbackCongr e.symm).app L ≪≫
    (Modules.pullbackComp f U.ι).symm.app L ≪≫
    (Modules.pullback f).mapIso i ≪≫ openPullUnit f⟩

private theorem trivialAffineBasis {X : Scheme.{u}} {L : X.Modules} (hL : IsLineBundle L) :
    TopologicalSpace.Opens.IsBasis {U : X.Opens | IsAffineOpen U ∧
      Nonempty ((Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)} := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro W x hx
  obtain ⟨U, hxU, ⟨i⟩⟩ := hL x
  obtain ⟨V, hV, hxV, hVU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ W ⊓ U from ⟨hx, hxU⟩)
  exact ⟨V, ⟨hV, subopenTrivial (hVU.trans inf_le_right) i⟩, hxV, hVU.trans inf_le_left⟩

private theorem finiteTrivialAffineCover {X : Scheme.{u}} [CompactSpace X] {L : X.Modules}
    (hL : IsLineBundle L) :
    ∃ (ι : Type u) (_ : Fintype ι) (U : ι → X.Opens),
      TopologicalSpace.IsOpenCover U ∧ ∀ i, IsAffineOpen (U i) ∧
        Nonempty ((Modules.pullback (U i).ι).obj L ≅
          SheafOfModules.unit (U i).toScheme.ringCatSheaf) := by
  classical
  choose U hU hxU _ using fun x : X =>
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (trivialAffineBasis hL) (show x ∈ (⊤ : X.Opens) from trivial)
  have hcover : TopologicalSpace.IsOpenCover U := by
    apply TopologicalSpace.IsOpenCover.mk
    apply top_unique
    rw [← SetLike.coe_subset_coe, TopologicalSpace.Opens.coe_iSup]
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun i ↦ (U i).isOpen) hcover.iSup_set_eq_univ.ge
  have hs' : TopologicalSpace.IsOpenCover fun j : s ↦ U ↑j := by
    simpa only [TopologicalSpace.IsOpenCover, eq_top_iff, ← SetLike.coe_subset_coe, TopologicalSpace.Opens.coe_top, TopologicalSpace.Opens.iSup_mk,
      TopologicalSpace.Opens.carrier_eq_coe, TopologicalSpace.Opens.coe_mk, Set.iUnion_subtype]
  exact ⟨s, inferInstance, fun i : s => U i, hs', fun i => hU i⟩

section

open Opposite TopologicalSpace

private noncomputable def moduleSheaf (X : Scheme.{u}) :
    X.Modules ⥤ TopCat.Sheaf (ModuleCat.{u} Γ(X, ⊤)) X :=
  SheafOfModules.forgetToSheafModuleCat X.ringCatSheaf (.op ⊤)
    (Limits.initialOpOfTerminal Limits.isTerminalTop)

private noncomputable def scalarSheaf {X : Scheme.{u}} {R : CommRingCat.{u}}
    (ρ : R ⟶ Γ(X, ⊤)) : X.Modules ⥤ TopCat.Sheaf (ModuleCat.{u} R) X :=
  moduleSheaf X ⋙ sheafCompose _ (ModuleCat.restrictScalars ρ.hom)

private noncomputable def gammaTop (X : Scheme.{u}) : X.Modules ⥤ ModuleCat.{u} Γ(X, ⊤) :=
  Modules.toPresheafOfModules X ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj (.op ⊤)

private theorem scalarSections_glue {X : Scheme.{u}} {R A : CommRingCat.{u}} (hR : IsField R)
    (f : R ⟶ A) (P : X.Opensᵒᵖ ⥤ ModuleCat.{u} R) (Q : X.Opensᵒᵖ ⥤ ModuleCat.{u} A)
    (hP : TopCat.Presheaf.IsSheaf P) (hQ : TopCat.Presheaf.IsSheaf Q)
    (j : P ⋙ ModuleCat.extendScalars f.hom ⟶ Q)
    {ι : Type u} [Fintype ι] (U : ι → X.Opens) (cover : IsOpenCover U)
    (h₁ : ∀ i, IsIso (j.app (op (U i))))
    (h₂ : ∀ i l, IsIso (j.app (op (U i ⊓ U l)))) : IsIso (j.app (op ⊤)) := by
  classical
  let E := ModuleCat.extendScalars f.hom
  haveI : PreservesFiniteLimits E :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat (.of_isField hR _)
  let c := (CategoryTheory.Pairwise.cocone U).op
  have hp : IsLimit ((P ⋙ E).mapCone c) :=
    isLimitOfPreserves E (hP.isSheafPairwiseIntersections U).some
  have hq : IsLimit (Q.mapCone c) := (hQ.isSheafPairwiseIntersections U).some
  let w := Functor.whiskerLeft (CategoryTheory.Pairwise.diagram U).op j
  haveI hw (i : (CategoryTheory.Pairwise ι)ᵒᵖ) : IsIso (w.app i) := by
    rcases i with ⟨i⟩
    cases i with
    | single i => exact h₁ i
    | pair i l => exact h₂ i l
  haveI : IsIso w := NatIso.isIso_of_isIso_app w
  let c' := (Cone.postcompose w).obj ((P ⋙ E).mapCone c)
  have hp' : IsLimit c' := (IsLimit.postcomposeHomEquiv (asIso w) _).symm hp
  let a := IsLimit.conePointUniqueUpToIso hp' hq
  have ha : a.hom = j.app (op (iSup U)) := by
    apply hq.hom_ext
    intro i
    exact (IsLimit.fac hq c' i).trans (j.naturality (c.π.app i))
  have h := a.isIso_hom
  rw [ha] at h
  exact Eq.mp (congrArg (fun V : X.Opens => IsIso (j.app (op V))) cover.iSup_eq_top) h

private noncomputable def moduleSections {X S : Scheme.{u}} (x : X ⟶ S) (L : X.Modules) :
    X.Opensᵒᵖ ⥤ ModuleCat Γ(S, ⊤) :=
  ((scalarSheaf x.appTop).obj L).obj

private noncomputable def baseSections {P X T : Scheme.{u}} (p : P ⟶ T) (q : P ⟶ X)
    (N : P.Modules) : X.Opensᵒᵖ ⥤ ModuleCat Γ(T, ⊤) :=
  (Opens.map q.base).op ⋙ moduleSections p N

private theorem baseSections_isSheaf {P X T : Scheme.{u}} (p : P ⟶ T) (q : P ⟶ X) (N : P.Modules) :
    TopCat.Presheaf.IsSheaf (baseSections p q N) :=
  ((TopCat.Sheaf.pushforward (ModuleCat Γ(T, ⊤)) q.base).obj ((scalarSheaf p.appTop).obj N)).2

private theorem sectionScalars {P X T S : Scheme.{u}} {p : P ⟶ T} {q : P ⟶ X}
    {f : T ⟶ S} {x : X ⟶ S} (w : p ≫ f = q ≫ x) (U : X.Opens) :
    (x.appTop ≫ X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op) ≫ q.app U =
      f.appTop ≫ p.appTop ≫ P.presheaf.map (homOfLE le_top : q ⁻¹ᵁ U ⟶ ⊤).op := by
  rw [Category.assoc, q.naturality]
  have e : x.appTop ≫ q.app (⊤ : X.Opens) =
      f.appTop ≫ p.appTop ≫ P.presheaf.map (homOfLE (le_top : q ⁻¹ᵁ (⊤ : X.Opens) ≤ ⊤)).op := by
    have h := congrArg Scheme.Hom.appTop w
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
    change x.appTop ≫ q.appTop =
      (f.appTop ≫ p.appTop) ≫ P.presheaf.map (homOfLE (le_top (a := (⊤ : P.Opens)))).op
    rw [h]
    have he : P.presheaf.map (homOfLE (le_top (a := (⊤ : P.Opens)))).op =
        𝟙 Γ(P, ⊤) := (congrArg P.presheaf.map (Subsingleton.elim _ _)).trans (P.presheaf.map_id _)
    rw [he, Category.comp_id]
  rw [← Category.assoc, e]
  simp only [Category.assoc, ← Functor.map_comp, ← op_comp]
  congr 3

private noncomputable def sectionAdjMap {P X T S : Scheme.{u}} {p : P ⟶ T} {q : P ⟶ X}
    {f : T ⟶ S} {x : X ⟶ S} (w : p ≫ f = q ≫ x)
    {L : X.Modules} {N : P.Modules} (j : L ⟶ (Modules.pushforward q).obj N) :
    moduleSections x L ⟶ baseSections p q N ⋙ ModuleCat.restrictScalars f.appTop.hom where
  app U := ModuleCat.ofHom
    (X := (moduleSections x L).obj U)
    (Y := (baseSections p q N ⋙ ModuleCat.restrictScalars f.appTop.hom).obj U) {
    toFun := fun s => j.app U.unop s
    map_add' := fun s t => map_add (j.app U.unop).hom s t
    map_smul' := by
      intro r s
      let V := U.unop
      let u : V ⟶ ⊤ := homOfLE le_top
      let v : (q ⁻¹ᵁ V) ⟶ ⊤ := homOfLE le_top
      change j.app V ((X.presheaf.map u.op (x.appTop r)) • (show Γ(L, V) from s)) =
        P.presheaf.map v.op (p.appTop (f.appTop r)) •
          (show Γ(N, q ⁻¹ᵁ V) from j.app V s)
      rw [Hom.app_smul]
      change q.app V (X.presheaf.map u.op (x.appTop r)) • (show Γ(N, q ⁻¹ᵁ V) from j.app V s) = _
      exact congrArg (fun a : Γ(P, q ⁻¹ᵁ V) =>
        a • (show Γ(N, q ⁻¹ᵁ V) from j.app V s))
        (congrArg (fun h : Γ(S, ⊤) ⟶ Γ(P, q ⁻¹ᵁ V) => h r) (sectionScalars w V)) }
  naturality U V g := by
    ext s
    exact congrArg (fun h : Γ(L, U.unop) ⟶ Γ(N, q ⁻¹ᵁ V.unop) => h s)
      (j.mapPresheaf.naturality g)

private noncomputable def sectionMap {P X T S : Scheme.{u}} {p : P ⟶ T} {q : P ⟶ X}
    {f : T ⟶ S} {x : X ⟶ S} (w : p ≫ f = q ≫ x)
    {L : X.Modules} {N : P.Modules} (j : L ⟶ (Modules.pushforward q).obj N) :
    moduleSections x L ⋙ ModuleCat.extendScalars f.appTop.hom ⟶ baseSections p q N where
  app U := ((ModuleCat.extendRestrictScalarsAdj f.appTop.hom).homEquiv _ _).symm
    ((sectionAdjMap w j).app U)
  naturality U V g := by
    dsimp only [Functor.comp_map]
    rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm]
    congr 1
    exact (sectionAdjMap w j).naturality g

private theorem affineRings {P X T S : Scheme.{u}} [IsAffine P] [IsAffine X] [IsAffine T] [IsAffine S]
    {p : P ⟶ T} {q : P ⟶ X} {f : T ⟶ S} {x : X ⟶ S}
    (h : IsPullback p q f x) : IsPushout f.appTop x.appTop p.appTop q.appTop := by
  have hs : IsPullback (Spec.map p.appTop) (Spec.map q.appTop)
      (Spec.map f.appTop) (Spec.map x.appTop) :=
    h.of_iso P.isoSpec T.isoSpec X.isoSpec S.isoSpec
      (toSpecΓ_naturality p) (toSpecΓ_naturality q)
      (toSpecΓ_naturality f) (toSpecΓ_naturality x)
  have ho : IsPullback p.appTop.op q.appTop.op f.appTop.op x.appTop.op :=
    IsPullback.of_map_of_faithful Scheme.Spec hs
  exact ho.unop.flip

private theorem affineOfSquare {P X T S : Scheme.{u}} [IsAffine X] [IsAffine T] [IsAffine S]
    {p : P ⟶ T} {q : P ⟶ X} {f : T ⟶ S} {x : X ⟶ S} (h : IsPullback p q f x) :
    IsAffine P :=
  IsAffine.of_isIso h.isoPullback.hom

private theorem openSquare {P X T S : Scheme.{u}}
    {p : P ⟶ T} {q : P ⟶ X} {f : T ⟶ S} {x : X ⟶ S}
    (h : IsPullback p q f x) (U : X.Opens) :
    IsPullback ((q ⁻¹ᵁ U).ι ≫ p) (q ∣_ U) f (U.ι ≫ x) :=
  (isPullback_morphismRestrict q U).flip.paste_horiz h

private theorem restrictionRingTop {X : Scheme.{u}} (U : X.Opens) :
    U.ι.appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE (le_top (a := U))).op := by
  let i : op (⊤ : X.Opens) ⟶ op (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) :=
    (homOfLE le_top).op
  let j : op (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) ⟶ op U :=
    (eqToHom U.ι_image_top.symm).op
  change X.presheaf.map i ≫ X.presheaf.map j = _
  exact (X.presheaf.map_comp i j).symm.trans
    (congrArg X.presheaf.map (Subsingleton.elim _ _))

private theorem openRings {P X T S : Scheme.{u}} [IsAffine T] [IsAffine S]
    {p : P ⟶ T} {q : P ⟶ X} {f : T ⟶ S} {x : X ⟶ S}
    (h : IsPullback p q f x) {U : X.Opens} (hU : IsAffineOpen U) :
    IsPushout f.appTop (x.appTop ≫ X.presheaf.map (homOfLE (le_top (a := U))).op)
      (p.appTop ≫ P.presheaf.map (homOfLE (le_top (a := q ⁻¹ᵁ U))).op) (q.app U) := by
  have hpb := openSquare h U
  letI : IsAffine U.toScheme := hU
  letI : IsAffine (q ⁻¹ᵁ U).toScheme := affineOfSquare hpb
  have hh := affineRings hpb
  apply hh.of_iso (Iso.refl _) (Iso.refl _) U.topIso (q ⁻¹ᵁ U).topIso
  · simp
  · simp only [Scheme.Hom.comp_appTop, Iso.refl_hom, Category.id_comp, Category.assoc,
      restrictionRingTop]
  · simp only [Scheme.Hom.comp_appTop, Iso.refl_hom, Category.id_comp, Category.assoc,
      restrictionRingTop]
  · have hi := (arrowResLEAppIso q U (q ⁻¹ᵁ U) le_rfl).hom.w
    change U.topIso.hom ≫ q.appLE U (q ⁻¹ᵁ U) le_rfl =
      (q.resLE U (q ⁻¹ᵁ U) le_rfl).appTop ≫ (q ⁻¹ᵁ U).topIso.hom at hi
    rw [q.appLE_eq_app (U := U)] at hi
    rw [show q ∣_ U = q.resLE U (q ⁻¹ᵁ U) le_rfl by simp [Scheme.Hom.resLE]]
    exact hi.symm

private noncomputable def gammaPushforward {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Modules.pushforward f ⋙ gammaTop Y ≅ gammaTop X ⋙ ModuleCat.restrictScalars f.appTop.hom := by
  refine NatIso.ofComponents (fun M => ?_) ?_
  · refine ModuleCat.isoMk (Iso.refl _) ?_
    intro r
    ext s
    let t : Γ(M, ⊤) := s
    rfl
  · intro M N g
    ext x
    rfl

private noncomputable def gammaSpec (R : CommRingCat.{u}) :
    moduleSpecΓFunctor (R := R) ≅
      gammaTop (Spec R) ⋙ ModuleCat.restrictScalars (ΓSpecIso R).inv.hom := by
  refine NatIso.ofComponents (fun M => ?_) ?_
  · refine ModuleCat.isoMk (Iso.refl _) ?_
    intro r
    ext s
    let t : Γ(M, ⊤) := s
    change (ΓSpecIso R).inv r • t =
      (Spec R).presheaf.map (homOfLE (le_top (a := (⊤ : (Spec R).Opens)))).op
        ((ΓSpecIso R).inv r) • t
    have he : (Spec R).presheaf.map (homOfLE (le_top (a := (⊤ : (Spec R).Opens)))).op =
        𝟙 Γ(Spec R, ⊤) := (congrArg (Spec R).presheaf.map (Subsingleton.elim _ _)).trans
          ((Spec R).presheaf.map_id _)
    exact congrArg (fun φ : Γ(Spec R, ⊤) ⟶ Γ(Spec R, ⊤) =>
      φ ((ΓSpecIso R).inv r) • t) he.symm
  · intro M N g
    ext x
    rfl

private noncomputable def gammaViaSpec (X : Scheme.{u}) :
    Modules.pushforward X.toSpecΓ ⋙ moduleSpecΓFunctor (R := Γ(X, ⊤)) ≅ gammaTop X := by
  let F := Modules.pushforward X.toSpecΓ
  let e := gammaSpec Γ(X, ⊤)
  let G := ModuleCat.restrictScalars (ΓSpecIso Γ(X, ⊤)).inv.hom
  refine Functor.isoWhiskerLeft F e ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (gammaPushforward X.toSpecΓ) G ≪≫
      Functor.associator _ _ _ ≪≫ ?_
  have he : X.toSpecΓ.appTop.hom.comp (ΓSpecIso Γ(X, ⊤)).inv.hom = RingHom.id _ := by
    rw [Scheme.toSpecΓ_appTop]
    exact congrArg CommRingCat.Hom.hom (ΓSpecIso Γ(X, ⊤)).inv_hom_id
  let i := ModuleCat.restrictScalarsComp' (ΓSpecIso Γ(X, ⊤)).inv.hom
    X.toSpecΓ.appTop.hom (RingHom.id _) he.symm
  exact Functor.isoWhiskerLeft (gammaTop X) (i.symm ≪≫ ModuleCat.restrictScalarsId _) ≪≫
    Functor.rightUnitor _

private noncomputable def gammaLeft (X : Scheme.{u}) : ModuleCat Γ(X, ⊤) ⥤ X.Modules :=
  tilde.functor _ ⋙ Modules.pullback X.toSpecΓ

private noncomputable def gammaAdj (X : Scheme.{u}) : gammaLeft X ⊣ gammaTop X :=
  ((tilde.adjunction (R := Γ(X, ⊤))).comp
    (Modules.pullbackPushforwardAdjunction X.toSpecΓ)).ofNatIsoRight (gammaViaSpec X)

end

private noncomputable def evalMap {S : Scheme.{u}} {F X : Over S} (L : X.left.Modules) :
    (Modules.pullback F.hom).obj ((Modules.pushforward X.hom).obj L) ⟶
    (Modules.pushforward (fst F X).left).obj ((Modules.pullback (snd F X).left).obj L) :=
  bc ((fst F X).w.trans (snd F X).w.symm) L

section

open Opposite TopologicalSpace
open scoped TensorProduct

private noncomputable def pullSquare {P X T S : Scheme.{u}} {p : P ⟶ T} {q : P ⟶ X}
    {f : T ⟶ S} {x : X ⟶ S} (w : p ≫ f = q ≫ x) (M : S.Modules) :
    (Modules.pullback p).obj ((Modules.pullback f).obj M) ≅
      (Modules.pullback q).obj ((Modules.pullback x).obj M) :=
  (Modules.pullbackComp p f).app M ≪≫ (Modules.pullbackCongr w).app M ≪≫
    ((Modules.pullbackComp q x).app M).symm

private theorem baseChangeUnit {P X T S : Scheme.{u}} {p : P ⟶ T} {q : P ⟶ X}
    {f : T ⟶ S} {x : X ⟶ S} (w : p ≫ f = q ≫ x) (M : S.Modules) :
    (Modules.pullback f).map ((Modules.pullbackPushforwardAdjunction x).unit.app M) ≫
      bc w ((Modules.pullback x).obj M) =
    (Modules.pullbackPushforwardAdjunction p).unit.app ((Modules.pullback f).obj M) ≫
      (Modules.pushforward p).map (pullSquare w M).hom := by
  let E := Modules.pullbackPushforwardAdjunction p
  let A := Modules.pullbackPushforwardAdjunction x
  let u := A.unit.app M
  apply (E.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm]
  change (Modules.pullback p).map ((Modules.pullback f).map u) ≫
      (E.homEquiv _ _).symm (bc w ((Modules.pullback x).obj M)) =
    (E.homEquiv _ _).symm (E.unit.app ((Modules.pullback f).obj M) ≫
      (Modules.pushforward p).map (pullSquare w M).hom)
  simp only [Functor.id_obj, Functor.comp_obj]
  have hh := E.homEquiv_unit ((Modules.pullback f).obj M)
    ((Modules.pullback q).obj ((Modules.pullback x).obj M)) (pullSquare w M).hom
  rw [← hh, Equiv.symm_apply_apply]
  change _ ≫ (E.homEquiv _ _).symm (E.homEquiv _ _ _) = _
  rw [Equiv.symm_apply_apply]
  change (Modules.pullback f ⋙ Modules.pullback p).map u ≫
    (pullSquare w _).hom ≫ (Modules.pullback q).map (A.counit.app _) = _
  let j := Modules.pullbackComp p f ≪≫ Modules.pullbackCongr w ≪≫ (Modules.pullbackComp q x).symm
  change (Modules.pullback f ⋙ Modules.pullback p).map u ≫
    j.hom.app _ ≫ (Modules.pullback q).map (A.counit.app _) = j.hom.app _
  rw [j.hom.naturality_assoc]
  change j.hom.app _ ≫ (Modules.pullback q).map ((Modules.pullback x).map u) ≫
    (Modules.pullback q).map (A.counit.app _) = _
  rw [← Functor.map_comp]
  have ht : (Modules.pullback x).map u ≫ A.counit.app ((Modules.pullback x).obj M) = 𝟙 _ :=
    A.left_triangle_components M
  simp only [Functor.id_obj] at ht ⊢
  rw [ht, (Modules.pullback q).map_id]
  exact Category.comp_id _

private theorem compareUnits {P X T S : Scheme.{u}} {p : P ⟶ T} {q : P ⟶ X}
    {f : T ⟶ S} {x : X ⟶ S} (w : p ≫ f = q ≫ x) (M : S.Modules) :
    let J := (Modules.pushforwardComp q x) ≪≫ (Modules.pushforwardCongr w.symm) ≪≫
      (Modules.pushforwardComp p f).symm
    (Modules.pullbackPushforwardAdjunction f).unit.app M ≫ (Modules.pushforward f).map
      ((Modules.pullbackPushforwardAdjunction p).unit.app ((Modules.pullback f).obj M) ≫
        (Modules.pushforward p).map (pullSquare w M).hom) =
    (Modules.pullbackPushforwardAdjunction x).unit.app M ≫ (Modules.pushforward x).map
      ((Modules.pullbackPushforwardAdjunction q).unit.app ((Modules.pullback x).obj M)) ≫
      J.hom.app ((Modules.pullback q).obj ((Modules.pullback x).obj M)) := by
  dsimp only
  rw [← baseChangeUnit, Functor.map_comp, ← Category.assoc]
  let E := Modules.pullbackPushforwardAdjunction f
  let z := (Modules.pullbackPushforwardAdjunction x).unit.app M
  have hz := E.unit.naturality z
  simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at hz
  change (E.unit.app M ≫ (Modules.pushforward f).map ((Modules.pullback f).map z)) ≫ _ = _
  rw [← hz, Category.assoc]
  have he := bcAdjoint w ((Modules.pullback x).obj M)
  rw [Adjunction.homEquiv_unit] at he
  change z ≫ (E.unit.app _ ≫ (Modules.pushforward f).map (bc w _)) = _
  rw [he]
  exact (Category.assoc _ _ _).symm

section

set_option maxHeartbeats 50000 in
private theorem descentByGenerator
    {R S T A B C : Type*}
    [SMul R A] [SMul S B] [SMul T C]
    (q : R → S) (l r : S → T)
    (Q : A → B) (L R' : B → C)
    (a : A) (b : B) (c : C)
    (ha : Function.Bijective (fun t : R => t • a))
    (hb : Function.Bijective (fun t : S => t • b))
    (hc : Function.Injective (fun t : T => t • c))
    (hQ : ∀ t : R, Q (t • a) = q t • b)
    (hL : ∀ t : S, L (t • b) = l t • c)
    (hR : ∀ t : S, R' (t • b) = r t • c)
    (desc : ∀ s, l s = r s → ∃! t, q t = s)
    (v : B) (hv : L v = R' v) :
    ∃! w, Q w = v := by
  obtain ⟨s, rfl⟩ := hb.surjective v
  rw [hL, hR] at hv
  obtain ⟨t, ht, hu⟩ := desc s (hc hv)
  refine ⟨t • a, ?_, ?_⟩
  · change Q (t • a) = s • b
    rw [hQ, ht]
  · intro w hw
    obtain ⟨t', rfl⟩ := ha.surjective w
    change Q (t' • a) = s • b at hw
    rw [hQ] at hw
    exact congrArg (fun x : R => x • a) (hu t' (hb.injective hw))

set_option maxHeartbeats 300000 in
private theorem unitGenerator {X : Scheme.{u}} (M : X.Modules)
    (i : M ≅ SheafOfModules.unit X.ringCatSheaf) (U : X.Opens)
    (s : Γ(M, U)) (hs : i.hom.app U s = (1 : Γ(X, U))) :
    Function.Bijective (fun c : Γ(X, U) => c • s) := by
  have h := Modules.Hom.isIso_iff_isIso_app.mp i.isIso_hom U
  have hb := ConcreteCategory.bijective_of_isIso (i.hom.app U)
  let j : Γ(M, U) → Γ(X, U) := fun t => i.hom.app U t
  have he (c : Γ(X, U)) : j (c • s) = c := by
    have hh := Modules.Hom.app_smul i.hom c s
    change j (c • s) = c * j s at hh
    change j s = 1 at hs
    rw [hh, hs, mul_one]
  constructor
  · intro a b hab
    exact (he a).symm.trans ((congrArg j hab).trans (he b))
  · intro m
    refine ⟨j m, hb.injective ?_⟩
    exact he _

set_option maxHeartbeats 50000 in
private noncomputable def unitSection {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (U : Y.Opens) (s : Γ(M, U)) :
    Γ((Modules.pullback f).obj M, f ⁻¹ᵁ U) :=
  ((Modules.pullbackPushforwardAdjunction f).unit.app M).app U s

set_option maxHeartbeats 380000 in
private theorem globalPullGenerator {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (i : M ≅ SheafOfModules.unit Y.ringCatSheaf)
    (U : Y.Opens) (s : Γ(M, U)) (hs : i.hom.app U s = (1 : Γ(Y, U))) :
    Function.Bijective (fun c : Γ(X, f ⁻¹ᵁ U) =>
      c • unitSection f M U s) := by
  let j := (Modules.pullback f).mapIso i ≪≫ pullUnit f
  apply unitGenerator _ j _ (unitSection f M U s)
  let A := Modules.pullbackPushforwardAdjunction f
  let F := Modules.pushforward f
  let N : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let P : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let m : M ⟶ N := i.hom
  let z : (Modules.pullback f).obj N ⟶ P := (pullUnit f).hom
  let x := (Modules.pullback f).map m
  have h : m ≫ A.unit.app N = A.unit.app M ≫ F.map x := A.unit.naturality m
  have h' : A.unit.app M ≫ F.map j.hom = m ≫ unitMap f := by
    change A.unit.app M ≫ F.map (x ≫ z) = _
    rw [F.map_comp, ← Category.assoc, ← h, Category.assoc]
    exact congrArg (fun t => m ≫ t) (pullUnit_app_unit f)
  have h'' : j.hom.app (f ⁻¹ᵁ U) (unitSection f M U s) =
      Modules.Hom.app (unitMap f) U (i.hom.app U s) :=
    congrArg (fun g => g.app U s) h'
  rw [hs] at h''
  exact h''.trans (map_one (f.app U).hom)

end

section

set_option maxHeartbeats 50000 in
private theorem generatorOfSemilinearBijective {R S M N : Type*} [SMul R M] [SMul S N]
    (f : R → S) (g : M → N) (m : M)
    (hf : Function.Bijective f) (hg : Function.Bijective g)
    (hcomm : ∀ r : R, g (r • m) = f r • g m) :
    Function.Bijective (fun r : R => r • m) ↔ Function.Bijective (fun s : S => s • g m) := by
  let gm : R → M := fun r => r • m
  let gn : S → N := fun s => s • g m
  have he : g ∘ gm = gn ∘ f := funext hcomm
  exact (hg.of_comp_iff' gm).symm.trans (he ▸ Function.Bijective.of_comp_iff gn hf)

set_option maxHeartbeats 50000 in
private theorem openUnitIso {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f]
    (M : B.Modules) {U : B.Opens} (hU : U ≤ f.opensRange) :
    IsIso (((Modules.pullbackPushforwardAdjunction f).unit.app M).app U) := by
  have he := congrArg (fun s => s.app U) (unit_toRestrict f M)
  simp only [Modules.Hom.comp_app, Modules.pushforward_map_app] at he
  haveI : IsIso (((Modules.restrictFunctorIsoPullback f).inv.app M).app (f ⁻¹ᵁ U)) :=
    Modules.Hom.isIso_iff_isIso_app.mp ((Modules.restrictFunctorIsoPullback f).app M).isIso_inv _
  exact (isIso_comp_right_iff _ (((Modules.restrictFunctorIsoPullback f).inv.app M).app _)).mp
    (he ▸ restrictUnit_isIso_app f M hU)

set_option maxHeartbeats 50000 in
private theorem compareUnits_app {P X T S : Scheme.{u}} {p : P ⟶ T} {q : P ⟶ X}
    {f : T ⟶ S} {x : X ⟶ S} (w : p ≫ f = q ≫ x) (M : S.Modules)
    (U : S.Opens) (v : Γ(M, U)) :
    let i := pullSquare w M
    let e : (q ≫ x) ⁻¹ᵁ U = (p ≫ f) ⁻¹ᵁ U := congrArg (fun j : P ⟶ S => j ⁻¹ᵁ U) w.symm
    i.hom.app (p ⁻¹ᵁ (f ⁻¹ᵁ U))
      (((Modules.pullbackPushforwardAdjunction p).unit.app ((Modules.pullback f).obj M)).app
        (f ⁻¹ᵁ U) (((Modules.pullbackPushforwardAdjunction f).unit.app M).app U v)) =
    ((Modules.pullback q).obj ((Modules.pullback x).obj M)).presheaf.map (eqToHom e.symm).op
      (((Modules.pullbackPushforwardAdjunction q).unit.app ((Modules.pullback x).obj M)).app
        (x ⁻¹ᵁ U) (((Modules.pullbackPushforwardAdjunction x).unit.app M).app U v)) := by
  have h := congrArg (fun g => g.app U v) (compareUnits w M)
  simp only [NatTrans.comp_app, Iso.trans_hom, Iso.symm_hom, Modules.Hom.comp_app,
    Modules.pushforward_map_app, Modules.pushforwardComp_hom_app_app,
    Modules.pushforwardComp_inv_app_app, Modules.pushforwardCongr_hom_app_app,
    Category.id_comp, Category.comp_id, ConcreteCategory.comp_apply] at h
  exact h

set_option maxHeartbeats 50000 in
private theorem transportGenerator {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}
    (h : U = V) (s : Γ(M, V)) :
    Function.Bijective (fun r : Γ(X, U) => r • M.presheaf.map (eqToHom h).op s) ↔
    Function.Bijective (fun r : Γ(X, V) => r • s) := by
  subst V
  rw [eqToHom_refl, op_id, M.presheaf.map_id]
  rfl

set_option maxHeartbeats 50000 in
private theorem openGenerator {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f] (M : B.Modules)
    {U : B.Opens} (hU : U ≤ f.opensRange) (s : Γ(M, U)) :
    Function.Bijective (fun t : Γ(B, U) => t • s) ↔
      Function.Bijective (fun t : Γ(A, f ⁻¹ᵁ U) => t • unitSection f M U s) := by
  haveI : IsIso (f.app U) := f.isIso_app U hU
  haveI := openUnitIso f M hU
  exact generatorOfSemilinearBijective (f.app U)
    (fun m => unitSection f M U m) s (ConcreteCategory.bijective_of_isIso (f.app U))
    (ConcreteCategory.bijective_of_isIso (((Modules.pullbackPushforwardAdjunction f).unit.app M).app U))
    (fun t => Modules.Hom.app_smul ((Modules.pullbackPushforwardAdjunction f).unit.app M) t s)

set_option maxHeartbeats 95000 in
private theorem localPullGenerator {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    (U : Y.Opens) (i : (Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (s : Γ(M, U)) (h : i.hom.app (U.ι ⁻¹ᵁ U) (unitSection U.ι M U s) = (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U))) :
    Function.Bijective (fun t : Γ(X, f ⁻¹ᵁ U) => t • unitSection f M U s) := by
  let V := f ⁻¹ᵁ U
  let p := f ∣_ U
  let w : p ≫ U.ι = V.ι ≫ f := morphismRestrict_ι f U
  let N := (Modules.pullback U.ι).obj M
  let O := (Modules.pullback f).obj M
  let P := (Modules.pullback V.ι).obj O
  let v := unitSection U.ι M U s
  let W := p ⁻¹ᵁ (U.ι ⁻¹ᵁ U)
  let W' := V.ι ⁻¹ᵁ V
  let e : W = W' := congrArg (fun j : V.toScheme ⟶ Y => j ⁻¹ᵁ U) w
  let j := pullSquare w M
  let z := unitSection p N (U.ι ⁻¹ᵁ U) v
  let z' := unitSection V.ι O V (unitSection f M U s)
  have hz : Function.Bijective (fun c : Γ(V.toScheme, W) => c • z) :=
    globalPullGenerator p N i (U.ι ⁻¹ᵁ U) v h
  have hj : Function.Bijective (fun c : Γ(V.toScheme, W) => c • j.hom.app W z) := by
    haveI := Modules.Hom.isIso_iff_isIso_app.mp j.isIso_hom W
    exact (generatorOfSemilinearBijective id (j.hom.app W) z Function.bijective_id
      (ConcreteCategory.bijective_of_isIso (j.hom.app W)) (fun t => Modules.Hom.app_smul j.hom t z)).mp hz
  have he : j.hom.app W z = P.presheaf.map (eqToHom e).op z' := compareUnits_app w M U s
  rw [he] at hj
  have hj' := (transportGenerator P e z').mp hj
  exact (openGenerator V.ι O (le_of_eq V.opensRange_ι.symm) _).mpr hj'

set_option maxHeartbeats 50000 in
private theorem localGenerator {Y : Scheme.{u}} (M : Y.Modules) (U : Y.Opens)
    (i : (Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    ∃ s : Γ(M, U), i.hom.app (U.ι ⁻¹ᵁ U) (unitSection U.ι M U s) = (1 : Γ(U.toScheme, U.ι ⁻¹ᵁ U))
      ∧ Function.Bijective (fun t : Γ(Y, U) => t • s) := by
  have hU : U ≤ U.ι.opensRange := le_of_eq U.opensRange_ι.symm
  haveI := openUnitIso U.ι M hU
  let W := U.ι ⁻¹ᵁ U
  haveI := Modules.Hom.isIso_iff_isIso_app.mp i.isIso_hom W
  obtain ⟨v, hv⟩ := (ConcreteCategory.bijective_of_isIso (i.hom.app W)).surjective (1 : Γ(U.toScheme,W))
  obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso
    (((Modules.pullbackPushforwardAdjunction U.ι).unit.app M).app U)).surjective v
  have he : unitSection U.ι M U s = v := hs
  exact ⟨s, (congrArg (fun t : Γ((Modules.pullback U.ι).obj M, W) => i.hom.app W t) he).trans hv,
    (openGenerator U.ι M hU s).mpr (he.symm ▸ unitGenerator _ i W v hv)⟩

end

section

set_option maxHeartbeats 50000 in
private theorem gammaAdj_unit_isIso (X : Scheme.{u}) [IsAffine X] (N : ModuleCat.{u} Γ(X, ⊤)) :
    IsIso ((gammaAdj X).unit.app N) := by
  let f := X.toSpecΓ
  let M := (tilde.functor Γ(X, ⊤)).obj N
  let a := tilde.adjunction (R := Γ(X, ⊤))
  let b := Modules.pullbackPushforwardAdjunction f
  let n := gammaViaSpec X
  let c := a.comp b
  haveI : IsIso (b.unit.app M) := by
    apply Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    have hU : U ≤ f.opensRange := by
      intro y _
      exact f.homeomorph.surjective y
    have he := congrArg (fun s => s.app U) (unit_toRestrict f M)
    simp only [Modules.Hom.comp_app, Modules.pushforward_map_app] at he
    haveI : IsIso (((Modules.restrictFunctorIsoPullback f).inv.app M).app (f ⁻¹ᵁ U)) :=
      Modules.Hom.isIso_iff_isIso_app.mp ((Modules.restrictFunctorIsoPullback f).app M).isIso_inv _
    exact (isIso_comp_right_iff _ (((Modules.restrictFunctorIsoPullback f).inv.app M).app _)).mp
      (he ▸ restrictUnit_isIso_app f M hU)
  have hh : (gammaAdj X).unit.app N = c.unit.app N ≫ n.hom.app ((tilde.functor _ ⋙ Modules.pullback f).obj N) := by
    rfl
  rw [hh, Adjunction.comp_unit_app]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' (inferInstanceAs (IsIso (a.unit.app N)))
    (inferInstanceAs (IsIso ((moduleSpecΓFunctor (R := Γ(X, ⊤))).map (b.unit.app M)))))
    (n.app _).isIso_hom

set_option maxHeartbeats 50000 in
private theorem isoOnBasis {X : Scheme.{u}} {M N : X.Modules} (g : M ⟶ N)
    {ι : Type u} (U : ι → X.Opens) (hU : Opens.IsBasis (Set.range U))
    (hg : ∀ i, IsIso (g.app (U i))) : IsIso g := by
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  have : IsIso (F.map g) := TopCat.Sheaf.isIso_iff_isIso_basis hU hg
  haveI : IsIso ((Modules.toPresheaf X).map g) :=
    inferInstanceAs (IsIso ((sheafToPresheaf _ _).map (F.map g)))
  exact isIso_of_reflects_iso g (Modules.toPresheaf X)

set_option maxHeartbeats 50000 in
private theorem gammaReflectsOnPoint {X : Scheme.{u}} [Subsingleton X] {M N : X.Modules}
    (g : M ⟶ N) [IsIso ((gammaTop X).map g)] : IsIso g := by
  apply isoOnBasis g (fun _ : PUnit.{u+1} => ⊤)
  · rw [Opens.isBasis_iff_nbhd]
    intro U x hx
    exact ⟨⊤, ⟨PUnit.unit, rfl⟩, trivial, fun y _ => (Subsingleton.elim x y) ▸ hx⟩
  · intro i
    exact inferInstanceAs (IsIso ((forget₂ (ModuleCat Γ(X, ⊤)) Ab).map ((gammaTop X).map g)))

set_option maxHeartbeats 50000 in
private theorem gammaCounitOnPoint (X : Scheme.{u}) [IsAffine X] [Subsingleton X] (M : X.Modules) :
    IsIso ((gammaAdj X).counit.app M) := by
  haveI : IsIso ((gammaAdj X).unit.app ((gammaTop X).obj M)) := gammaAdj_unit_isIso _ _
  have h := (gammaAdj X).right_triangle_components M
  haveI : IsIso ((gammaAdj X).unit.app ((gammaTop X).obj M) ≫
      (gammaTop X).map ((gammaAdj X).counit.app M)) := by
    rw [h]
    infer_instance
  haveI : IsIso ((gammaTop X).map ((gammaAdj X).counit.app M)) :=
    IsIso.of_isIso_comp_left ((gammaAdj X).unit.app ((gammaTop X).obj M)) _
  exact gammaReflectsOnPoint _

set_option maxHeartbeats 50000 in
private noncomputable def gammaPullMap {T S : Scheme.{u}} (f : T ⟶ S) (M : S.Modules) :
    (ModuleCat.extendScalars f.appTop.hom).obj ((gammaTop S).obj M) ⟶
      (gammaTop T).obj ((Modules.pullback f).obj M) :=
  ((ModuleCat.extendRestrictScalarsAdj f.appTop.hom).homEquiv _ _).symm
    ((gammaTop S).map ((Modules.pullbackPushforwardAdjunction f).unit.app M) ≫
      (gammaPushforward f).hom.app _)

set_option maxHeartbeats 50000 in
private theorem gammaPullMap_isIso {T S : Scheme.{u}} [IsAffine T] (f : T ⟶ S)
    (M : S.Modules) [IsIso ((gammaAdj S).counit.app M)] : IsIso (gammaPullMap f M) := by
  let tR := gammaAdj S
  let tS := gammaAdj T
  let e := ModuleCat.extendRestrictScalarsAdj f.appTop.hom
  let p := Modules.pullbackPushforwardAdjunction f
  let n := gammaPushforward f
  let a := (tR.comp p).ofNatIsoRight n
  let c := e.comp tS
  let i := c.leftAdjointUniq a
  let N := (gammaTop S).obj M
  have step : (tS.homEquiv _ _) (i.hom.app N ≫ (Modules.pullback f).map (tR.counit.app M)) =
      gammaPullMap f M := by
    apply (e.homEquiv _ _).injective
    have hComp := congrFun (congrFun (Adjunction.comp_homEquiv e tS) N)
      ((Modules.pullback f).obj M)
    have hApply := congrFun (congrArg DFunLike.coe hComp)
      (i.hom.app N ≫ (Modules.pullback f).map (tR.counit.app M))
    calc
      _ = (c.homEquiv N ((Modules.pullback f).obj M))
          (i.hom.app N ≫ (Modules.pullback f).map (tR.counit.app M)) := hApply.symm
      _ = _ := by
        rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app]
        change a.unit.app N ≫ (gammaTop T ⋙ ModuleCat.restrictScalars f.appTop.hom).map
          ((Modules.pullback f).map (tR.counit.app M)) = _
        have unit_a : a.unit.app N = tR.unit.app N ≫
            (gammaTop S).map (p.unit.app ((gammaLeft S).obj N)) ≫ n.hom.app _ := by
          rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply,
            Adjunction.homEquiv_id, Adjunction.comp_unit_app]
          simp
        rw [unit_a, Category.assoc, Category.assoc, ← n.hom.naturality]
        change tR.unit.app N ≫ (gammaTop S).map (p.unit.app ((gammaLeft S).obj N)) ≫
            (gammaTop S).map ((Modules.pushforward f).map
              ((Modules.pullback f).map (tR.counit.app M))) ≫ n.hom.app _ = _
        have hp := (p.unit.naturality (tR.counit.app M)).symm
        simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hp
        rw [← Functor.map_comp_assoc, hp, Functor.map_comp]
        have ht : tR.unit.app N ≫ (gammaTop S).map (tR.counit.app M) = 𝟙 N :=
          tR.right_triangle_components M
        simp only [Category.assoc]
        rw [← Category.assoc (tR.unit.app N), ht]
        simp only [Functor.id_obj] at *
        rw [Category.id_comp]
        exact (Equiv.apply_symm_apply (e.homEquiv _ _) _).symm
  rw [← step, Adjunction.homEquiv_unit]
  haveI : IsIso (tS.unit.app ((ModuleCat.extendScalars f.appTop.hom).obj N)) :=
    gammaAdj_unit_isIso _ _
  infer_instance

end

private noncomputable def ringSquareMap {R A B D : CommRingCat.{u}} {f : R ⟶ A}
    {g : R ⟶ B} {a : A ⟶ D} {b : B ⟶ D} (w : f ≫ a = g ≫ b) :
    (ModuleCat.restrictScalars g.hom).obj (ModuleCat.of B B) ⟶
      (ModuleCat.restrictScalars f.hom).obj
        ((ModuleCat.restrictScalars a.hom).obj (ModuleCat.of D D)) :=
  ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars g.hom).obj (ModuleCat.of B B))
    (Y := (ModuleCat.restrictScalars f.hom).obj
      ((ModuleCat.restrictScalars a.hom).obj (ModuleCat.of D D))) {
    toFun := b
    map_add' := map_add b.hom
    map_smul' := fun r s => by
      let c : B := s
      change b.hom (g.hom r * c) = a.hom (f.hom r) * b.hom c
      rw [map_mul]
      exact congrArg (fun t : D => t * b s) (congrArg (fun k : R ⟶ D => k r) w.symm) }

private theorem ringSquareMap_isIso {R A B D : CommRingCat.{u}} {f : R ⟶ A}
    {g : R ⟶ B} {a : A ⟶ D} {b : B ⟶ D} (h : IsPushout f g a b) :
    IsIso (((ModuleCat.extendRestrictScalarsAdj f.hom).homEquiv _ _).symm
      (ringSquareMap h.w)) := by
  letI : Algebra R A := f.hom.toAlgebra
  letI : Algebra R B := g.hom.toAlgebra
  letI : Algebra A D := a.hom.toAlgebra
  letI : Algebra B D := b.hom.toAlgebra
  letI : Algebra R D := (f ≫ a).hom.toAlgebra
  letI : IsScalarTower R A D := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower R B D := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom h.w)
  letI : Algebra.IsPushout R A B D := CommRingCat.isPushout_iff_isPushout.mp h
  let U := (ModuleCat.restrictScalars g.hom).obj (ModuleCat.of B B)
  let V := (ModuleCat.restrictScalars a.hom).obj (ModuleCat.of D D)
  let i : (ModuleCat.extendScalars f.hom).obj U ≅ V :=
    (Algebra.IsPushout.equiv R A B D).toLinearEquiv.toModuleIso
  suffices he : ((ModuleCat.extendRestrictScalarsAdj f.hom).homEquiv _ _).symm
      (ringSquareMap h.w) = i.hom by
    rw [he]
    exact i.isIso_hom
  apply ((ModuleCat.extendRestrictScalarsAdj f.hom).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  apply ConcreteCategory.hom_ext
  intro x
  rw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply]
  let y : B := x
  change b y = Algebra.IsPushout.equiv R A B D (1 ⊗ₜ y)
  have he := Algebra.IsPushout.equiv_tmul (R := R) (S := A) (R' := B) (S' := D) (1 : A) y
  exact (he.trans (by simp [RingHom.algebraMap_toAlgebra])).symm


set_option maxHeartbeats 100000 in
private noncomputable def generatorIso {R : CommRingCat.{u}} (A : ModuleCat.{u} R) (a : A)
    (h : Function.Bijective (fun t : R => t • a)) : ModuleCat.of R R ≅ A :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R A a) h).toModuleIso

set_option maxHeartbeats 100000 in
private theorem affineSectionMapIso {P X T S : Scheme.{u}} [IsAffine T] [IsAffine S]
    {p : P ⟶ T} {q : P ⟶ X} {f : T ⟶ S} {x : X ⟶ S} (h : IsPullback p q f x)
    (L : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (i : (Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    IsIso ((sectionMap h.w ((Modules.pullbackPushforwardAdjunction q).unit.app L)).app (op U)) := by
  obtain ⟨s, hs, hs'⟩ := localGenerator L U i
  let N := (Modules.pullback q).obj L
  let V := q ⁻¹ᵁ U
  let b := unitSection q L U s
  have hb := localPullGenerator q L U i s hs
  let g := x.appTop ≫ X.presheaf.map (homOfLE (le_top (a := U))).op
  let a := p.appTop ≫ P.presheaf.map (homOfLE (le_top (a := V))).op
  let e := q.app U
  let F := ModuleCat.extendScalars f.appTop.hom
  let E := ModuleCat.extendRestrictScalarsAdj f.appTop.hom
  let A : ModuleCat Γ(X, U) := ModuleCat.of Γ(X, U) Γ(L, U)
  let B : ModuleCat Γ(P, V) := ModuleCat.of Γ(P, V) Γ(N, V)
  let iA := (ModuleCat.restrictScalars g.hom).mapIso (generatorIso A s hs')
  let iB := (ModuleCat.restrictScalars a.hom).mapIso (generatorIso B b hb)
  let H := openRings h hU
  let m := (E.homEquiv _ _).symm (ringSquareMap H.w)
  let j : F.obj ((ModuleCat.restrictScalars g.hom).obj A) ⟶ (ModuleCat.restrictScalars a.hom).obj B :=
    (sectionMap h.w ((Modules.pullbackPushforwardAdjunction q).unit.app L)).app (op U)
  haveI : IsIso m := ringSquareMap_isIso H
  have he : F.map iA.hom ≫ j = m ≫ iB.hom := by
    apply (E.homEquiv _ _).injective
    have h₁ := E.homEquiv_naturality_left iA.hom j
    have h₂ := E.homEquiv_naturality_right m iB.hom
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    change iA.hom ≫ (E.homEquiv _ _) ((E.homEquiv _ _).symm _) =
      (E.homEquiv _ _) ((E.homEquiv _ _).symm _) ≫ _
    let Adj : (ModuleCat.restrictScalars g.hom).obj A ⟶
      (ModuleCat.restrictScalars f.appTop.hom).obj ((ModuleCat.restrictScalars a.hom).obj B) :=
        (sectionAdjMap h.w ((Modules.pullbackPushforwardAdjunction q).unit.app L)).app (op U)
    change iA.hom ≫ (E.homEquiv _ _) ((E.homEquiv _ _).symm Adj) = _
    let Z := (ModuleCat.restrictScalars g.hom).obj (ModuleCat.of Γ(X,U) Γ(X,U))
    let W := (ModuleCat.restrictScalars a.hom).obj (ModuleCat.of Γ(P,V) Γ(P,V))
    let j₀ : Z ⟶ (ModuleCat.restrictScalars f.appTop.hom).obj W := ringSquareMap H.w
    have hm : E.homEquiv Z W m = j₀ := (E.homEquiv Z W).apply_symm_apply j₀
    change iA.hom ≫ (E.homEquiv _ _) ((E.homEquiv _ _).symm Adj) =
      (E.homEquiv Z W m) ≫ (ModuleCat.restrictScalars f.appTop.hom).map iB.hom
    rw [Equiv.apply_symm_apply, hm]
    apply ConcreteCategory.hom_ext
    intro t
    let c : Γ(X, U) := t
    change ((Modules.pullbackPushforwardAdjunction q).unit.app L).app U (c • s) =
      e c • (show Γ(N,V) from b)
    exact Modules.Hom.app_smul ((Modules.pullbackPushforwardAdjunction q).unit.app L) c s
  have : IsIso (F.map iA.hom ≫ j) := by
    rw [he]
    exact IsIso.comp_isIso' (ringSquareMap_isIso H) iB.isIso_hom 
  exact (isIso_comp_left_iff (F.map iA.hom) j).mp this

set_option maxHeartbeats 100000 in
private theorem compactSectionMapIso {P X T S : Scheme.{u}} [IsAffine T] [IsAffine S] [CompactSpace X]
    {p : P ⟶ T} {q : P ⟶ X} {f : T ⟶ S} {x : X ⟶ S} [IsSeparated x]
    (h : IsPullback p q f x) (hf : IsField Γ(S, ⊤)) (L : X.Modules) (hL : IsLineBundle L) :
    IsIso ((sectionMap h.w ((Modules.pullbackPushforwardAdjunction q).unit.app L)).app (op ⊤)) := by
  obtain ⟨ι, hι, U, hcover, hU⟩ := finiteTrivialAffineCover hL
  letI := hι
  refine scalarSections_glue hf f.appTop _ _ ((scalarSheaf x.appTop).obj L).2
    (baseSections_isSheaf p q _) _ U hcover ?_ ?_
  · intro i
    exact affineSectionMapIso h L (hU i).1 (hU i).2.some
  · intro i j
    have hA := (isAffineHom_diagonal_iff (f := x)).mp
      (inferInstance : IsAffineHom (pullback.diagonal x)) ⊤ (isAffineOpen_top S)
        (U i) (by simp) (U j) (by simp) (hU i).1 (hU j).1
    exact affineSectionMapIso h L hA (subopenTrivial inf_le_left (hU i).2.some).some

section


set_option maxHeartbeats 95000 in
private theorem gammaBc_unit {P X T S : Scheme.{u}} {p : P ⟶ T} {q : P ⟶ X}
    {f : T ⟶ S} {x : X ⟶ S} (w : p ≫ f = q ≫ x) (M : X.Modules)
    (s : Γ(M, ⊤)) :
    (bc w M).app ⊤ (((Modules.pullbackPushforwardAdjunction f).unit.app
      ((Modules.pushforward x).obj M)).app ⊤ s) =
    ((Modules.pullbackPushforwardAdjunction q).unit.app M).app ⊤ s := by
  have h := bcAdjoint w M
  rw [Adjunction.homEquiv_unit] at h
  have hh := congrArg (fun g => g.app ⊤ s) h
  simp only [Modules.Hom.comp_app, Modules.pushforward_map_app,
    pushforwardComp_hom_app_app, pushforwardComp_inv_app_app, pushforwardCongr_hom_app_app] at hh
  let N := (Modules.pullback q).obj M
  let v := ((Modules.pullbackPushforwardAdjunction q).unit.app M).app ⊤ s
  change _ = (N.presheaf.map ((eqToHom (rfl : (⊤ : P.Opens) = ⊤)).op)) v at hh
  let A := (Modules.pullback f).obj ((Modules.pushforward x).obj M)
  let B := (Modules.pushforward p).obj N
  let a : Γ(M, ⊤) ⟶ Γ(A, ⊤) := ((Modules.pullbackPushforwardAdjunction f).unit.app ((Modules.pushforward x).obj M)).app ⊤
  let b : Γ(A, ⊤) ⟶ Γ(B, ⊤) := (bc w M).app ⊤
  change b (a s) = v
  change (a ≫ b) s = (N.presheaf.map ((eqToHom (rfl : (⊤ : P.Opens) = ⊤)).op)) v at hh
  have hi : N.presheaf.map ((eqToHom (rfl : (⊤ : P.Opens) = ⊤)).op) = 𝟙 Γ(N, ⊤) :=
    N.presheaf.map_id (.op ⊤)
  exact (ConcreteCategory.comp_apply a b s).symm.trans
    (hh.trans (congrArg (fun j : Γ(N, ⊤) ⟶ Γ(N, ⊤) => j v) hi))

set_option maxHeartbeats 95000 in
private noncomputable def moduleSectionsTopIso {X S : Scheme.{u}} (x : X ⟶ S) (M : X.Modules) :
    (moduleSections x M).obj (op ⊤) ≅ (gammaTop S).obj ((Modules.pushforward x).obj M) := by
  refine ModuleCat.isoMk (Iso.refl _) ?_
  intro r
  simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  ext s
  let v : Γ(M, ⊤) := s
  let f : op (⊤ : X.Opens) ⟶ op (⊤ : X.Opens) := (homOfLE le_top).op
  change x.appTop r • v = X.presheaf.map f (x.appTop r) • v
  have hf : X.presheaf.map f = 𝟙 Γ(X, ⊤) :=
    (congrArg X.presheaf.map (Subsingleton.elim _ _)).trans (X.presheaf.map_id _)
  rw [hf]
  rfl

set_option maxHeartbeats 95000 in
private noncomputable def baseSectionsTopIso {P X T : Scheme.{u}} (p : P ⟶ T) (q : P ⟶ X)
    (N : P.Modules) :
    (baseSections p q N).obj (op ⊤) ≅ (gammaTop T).obj ((Modules.pushforward p).obj N) :=
  moduleSectionsTopIso p N

set_option maxHeartbeats 95000 in
private theorem gammaBc_comp {P X T S : Scheme.{u}} {p : P ⟶ T} {q : P ⟶ X}
    {f : T ⟶ S} {x : X ⟶ S} (w : p ≫ f = q ≫ x) (M : X.Modules) :
    (ModuleCat.extendScalars f.appTop.hom).map (moduleSectionsTopIso x M).hom ≫
       (gammaPullMap f ((Modules.pushforward x).obj M) ≫ (gammaTop T).map (bc w M)) =
    (sectionMap w ((Modules.pullbackPushforwardAdjunction q).unit.app M)).app (op ⊤) ≫
       (baseSectionsTopIso p q ((Modules.pullback q).obj M)).hom := by
  let E := ModuleCat.extendScalars f.appTop.hom
  let R := ModuleCat.restrictScalars f.appTop.hom
  let e := ModuleCat.extendRestrictScalarsAdj f.appTop.hom
  let N := (Modules.pullback q).obj M
  let M₀ := (Modules.pushforward x).obj M
  let A := (moduleSections x M).obj (op ⊤)
  let B := (baseSections p q N).obj (op ⊤)
  let A' := (gammaTop S).obj M₀
  let B' := (gammaTop T).obj ((Modules.pushforward p).obj N)
  let D := (gammaTop T).obj ((Modules.pullback f).obj M₀)
  let i : A ⟶ A' := (moduleSectionsTopIso x M).hom
  let j : B ⟶ B' := (baseSectionsTopIso p q N).hom
  let c : D ⟶ B' := (gammaTop T).map (bc w M)
  let u : A' ⟶ R.obj D :=
    (gammaTop S).map ((Modules.pullbackPushforwardAdjunction f).unit.app M₀) ≫
      (gammaPushforward f).hom.app _
  let v : A ⟶ R.obj B :=
    (sectionAdjMap w ((Modules.pullbackPushforwardAdjunction q).unit.app M)).app (op ⊤)
  change E.map i ≫ ((e.homEquiv A' D).symm u ≫ c) =
    (e.homEquiv A B).symm v ≫ j
  apply (e.homEquiv A B').injective
  calc
    _ = i ≫ u ≫ R.map c := by
      rw [e.homEquiv_naturality_left, e.homEquiv_naturality_right, Equiv.apply_symm_apply]
    _ = v ≫ R.map j := by
      apply ConcreteCategory.hom_ext
      intro s
      exact gammaBc_unit w M s
    _ = _ := by
      rw [e.homEquiv_naturality_right, Equiv.apply_symm_apply]

set_option maxHeartbeats 95000 in
private theorem affineBaseChange {P X T S : Scheme.{u}} [IsAffine T] [IsAffine S] [Subsingleton S]
    [CompactSpace X] {p : P ⟶ T} {q : P ⟶ X} {f : T ⟶ S} {x : X ⟶ S} [IsSeparated x]
    (h : IsPullback p q f x) (hf : IsField Γ(S, ⊤)) (M : X.Modules) (hM : IsLineBundle M) :
    IsIso ((bc h.w M).app ⊤) := by
  let f₁ := (ModuleCat.extendScalars f.appTop.hom).map (moduleSectionsTopIso x M).hom
  let f₂ := gammaPullMap f ((Modules.pushforward x).obj M)
  let f₃ := (gammaTop T).map (bc h.w M)
  haveI : IsIso ((gammaAdj S).counit.app ((Modules.pushforward x).obj M)) := gammaCounitOnPoint _ _
  haveI : IsIso f₂ := gammaPullMap_isIso _ _
  haveI : IsIso ((sectionMap h.w ((Modules.pullbackPushforwardAdjunction q).unit.app M)).app (op ⊤)) :=
    compactSectionMapIso h hf M hM
  haveI : IsIso (f₁ ≫ (f₂ ≫ f₃)) := by
    change IsIso (_ ≫ (_ ≫ _))
    rw [gammaBc_comp]
    exact IsIso.comp_isIso' (compactSectionMapIso h hf M hM)
      (baseSectionsTopIso p q ((Modules.pullback q).obj M)).isIso_hom
  haveI : IsIso (f₂ ≫ f₃) := (isIso_comp_left_iff f₁ _).mp inferInstance
  haveI : IsIso f₃ := (isIso_comp_left_iff f₂ _).mp inferInstance
  exact inferInstanceAs (IsIso ((forget₂ (ModuleCat Γ(T, ⊤)) Ab).map f₃))

end

set_option maxHeartbeats 120000 in
private theorem pullComp_assoc_inv {A B C D : Scheme.{u}}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (N : D.Modules) :
    (Modules.pullback a).map ((Modules.pullbackComp b c).inv.app N) ≫
      (Modules.pullbackComp a b).hom.app ((Modules.pullback c).obj N) =
    (Modules.pullbackComp a (b ≫ c)).hom.app N ≫
      (Modules.pullbackCongr (Category.assoc a b c).symm).hom.app N ≫
      (Modules.pullbackComp (a ≫ b) c).inv.app N := by
  have h := congrArg (fun t => t.app N)
    (Modules.pseudofunctor_associativity a b c)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, Category.comp_id,
    eqToHom_app] at h
  have hcongr := pullbackCongr_app_eqToHom (Category.assoc a b c).symm N
  rw [← hcongr] at h
  apply (cancel_mono ((Modules.pullbackComp (a ≫ b) c).hom.app N)).mp
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [← cancel_epi ((Modules.pullbackComp a (b ≫ c)).inv.app N)]
  simp only [Iso.inv_hom_id_app_assoc]
  exact h

set_option maxHeartbeats 100000 in
private theorem pullComp_congr_first {A B C : Scheme.{u}} {i j : A ⟶ B}
    (e : i = j) (f : B ⟶ C) (N : C.Modules) :
    (Modules.pullbackComp i f).inv.app N ≫
      (Modules.pullbackCongr e).hom.app ((Modules.pullback f).obj N) =
    (Modules.pullbackCongr (congrArg (fun m => m ≫ f) e)).hom.app N ≫
      (Modules.pullbackComp j f).inv.app N := by
  subst j
  simp [Modules.pullbackCongr]

set_option maxHeartbeats 220000 in
private theorem bc_paste_open {P X T S T' P' : Scheme.{u}} {p : P ⟶ T} {q : P ⟶ X}
    {f : T ⟶ S} {x : X ⟶ S} {i : T' ⟶ T} {j : P' ⟶ P} {p' : P' ⟶ T'}
    (w : p ≫ f = q ≫ x) (w' : p' ≫ i = j ≫ p)
    (wo : p' ≫ (i ≫ f) = (j ≫ q) ≫ x) (M : X.Modules) :
    (Modules.pullbackComp i f).inv.app ((Modules.pushforward x).obj M) ≫
      (Modules.pullback i).map (bc w M) ≫ bc w' ((Modules.pullback q).obj M) ≫
      (Modules.pushforward p').map ((Modules.pullbackComp j q).hom.app M) =
      bc wo M := by
  let N := (Modules.pushforward x).obj M
  let V := (Modules.pullback f).obj N
  let L := (Modules.pullback q).obj M
  let d : Over.mk (p ≫ f) ⟶ Over.mk f := Over.homMk p rfl
  let z : Over.mk (p ≫ f) ⟶ Over.mk x := Over.homMk q w.symm
  let o : Over.mk (j ≫ (p ≫ f)) ⟶ Over.mk (p ≫ f) := Over.homMk j rfl
  have he : p' ≫ (i ≫ f) = (j ≫ p) ≫ f :=
    (Category.assoc p' i f).symm.trans (congrArg (fun m => m ≫ f) w')
  let σ : (Modules.pullback p).obj V ⟶ L := evaluate d z M
  have hσ : ((Modules.pullbackPushforwardAdjunction p).homEquiv _ _).symm (bc w M) = σ := by
    unfold bc
    rw [Equiv.symm_apply_apply]
    rfl
  let E := Modules.pullbackPushforwardAdjunction p'
  let α := (Modules.pullbackComp i f).inv.app N
  let β := (Modules.pullback i).map (bc w M)
  let γ := bc w' L
  let δ := (Modules.pullbackComp j q).hom.app M
  let δ' := (Modules.pushforward p').map δ
  change α ≫ β ≫ γ ≫ δ' = bc wo M
  apply (E.homEquiv _ _).symm.injective
  have hα := E.homEquiv_naturality_left_symm α (β ≫ γ ≫ δ')
  have hβ := E.homEquiv_naturality_left_symm β (γ ≫ δ')
  have hγ := E.homEquiv_naturality_right_symm γ δ
  rw [hα]
  simp only [Functor.comp_obj]
  rw [hβ, hγ]
  have hγ' : (E.homEquiv _ _).symm γ =
      (Modules.pullbackComp p' i).hom.app ((Modules.pushforward p).obj L) ≫
      (Modules.pullbackCongr w').hom.app ((Modules.pushforward p).obj L) ≫
      (Modules.pullbackComp j p).inv.app ((Modules.pushforward p).obj L) ≫
      (Modules.pullback j).map ((Modules.pullbackPushforwardAdjunction p).counit.app L) :=
    (E.homEquiv _ _).symm_apply_apply _
  rw [hγ']
  have hwo : (E.homEquiv _ _).symm (bc wo M) =
      (Modules.pullbackComp p' (i ≫ f)).hom.app N ≫
      (Modules.pullbackCongr wo).hom.app N ≫ (Modules.pullbackComp (j ≫ q) x).inv.app N ≫
      (Modules.pullback (j ≫ q)).map ((Modules.pullbackPushforwardAdjunction x).counit.app M) :=
    (E.homEquiv _ _).symm_apply_apply _
  rw [hwo]
  simp only [Category.assoc]
  change (Modules.pullback p').map ((Modules.pullbackComp i f).inv.app N) ≫
      (Modules.pullback p').map ((Modules.pullback i).map (bc w M)) ≫
      (Modules.pullbackComp p' i).hom.app ((Modules.pushforward p).obj L) ≫
      (Modules.pullbackCongr w').hom.app ((Modules.pushforward p).obj L) ≫
      (Modules.pullbackComp j p).inv.app ((Modules.pushforward p).obj L) ≫
      (Modules.pullback j).map ((Modules.pullbackPushforwardAdjunction p).counit.app L) ≫
      (Modules.pullbackComp j q).hom.app M =
    (Modules.pullbackComp p' (i ≫ f)).hom.app N ≫
      (Modules.pullbackCongr wo).hom.app N ≫ (Modules.pullbackComp (j ≫ q) x).inv.app N ≫
      (Modules.pullback (j ≫ q)).map ((Modules.pullbackPushforwardAdjunction x).counit.app M)
  have h₁ := ((Modules.pullbackComp p' i).hom.naturality_assoc (bc w M)
    ((Modules.pullbackCongr w').hom.app _ ≫ (Modules.pullbackComp j p).inv.app _ ≫
      (Modules.pullback j).map ((Modules.pullbackPushforwardAdjunction p).counit.app L) ≫
      (Modules.pullbackComp j q).hom.app M))
  have h₂ := ((Modules.pullbackCongr w').hom.naturality_assoc (bc w M)
    ((Modules.pullbackComp j p).inv.app _ ≫
      (Modules.pullback j).map ((Modules.pullbackPushforwardAdjunction p).counit.app L) ≫
      (Modules.pullbackComp j q).hom.app M))
  have h₃ := ((Modules.pullbackComp j p).inv.naturality_assoc (bc w M)
    ((Modules.pullback j).map ((Modules.pullbackPushforwardAdjunction p).counit.app L) ≫
      (Modules.pullbackComp j q).hom.app M))
  simp only [Functor.comp_map] at h₁ h₃
  rw [h₁, h₂, h₃, ← Functor.map_comp_assoc]
  have hσ' : (Modules.pullback p).map (bc w M) ≫
      (Modules.pullbackPushforwardAdjunction p).counit.app L = σ := hσ
  rw [hσ']
  rw [← Category.assoc (f := (Modules.pullback p').map ((Modules.pullbackComp i f).inv.app N)),
    pullComp_assoc_inv]
  simp only [Category.assoc]
  rw [← Category.assoc (f := (Modules.pullbackComp (p' ≫ i) f).inv.app N), pullComp_congr_first]
  simp only [Category.assoc]
  have h₄ :
      (Modules.pullbackComp j p).inv.app V ≫
        (Modules.pullback j).map σ ≫ (Modules.pullbackComp j q).hom.app M =
      evaluate (o ≫ d) (o ≫ z) M := by
    have hh := evaluate_reindex o d z M
    have hid : ((Modules.pullbackCongr (rfl : j ≫ p = j ≫ p)).app V).hom = 𝟙 _ := rfl
    unfold reindex at hh
    change (((Modules.pullbackCongr (rfl : j ≫ p = j ≫ p)).app V).hom ≫
      ((Modules.pullbackComp j p).app V).inv ≫ (Modules.pullback j).map σ) ≫
      ((Modules.pullbackComp j q).app M).hom = _ at hh
    rw [hid, Category.id_comp, Category.assoc] at hh
    exact hh
  rw [h₄]
  let wo' : (j ≫ p) ≫ f = (j ≫ q) ≫ x := (o ≫ d).w.trans (o ≫ z).w.symm
  change (Modules.pullbackComp p' (i ≫ f)).hom.app N ≫
      (Modules.pullbackCongr (Category.assoc p' i f).symm).hom.app N ≫
      (Modules.pullbackCongr (congrArg (fun m => m ≫ f) w')).hom.app N ≫
      (Modules.pullbackComp (j ≫ p) f).inv.app N ≫
      (Modules.pullbackComp (j ≫ p) f).hom.app N ≫
      (Modules.pullbackCongr wo').hom.app N ≫
      (Modules.pullbackComp (j ≫ q) x).inv.app N ≫
      (Modules.pullback (j ≫ q)).map ((Modules.pullbackPushforwardAdjunction x).counit.app M) =
    (Modules.pullbackComp p' (i ≫ f)).hom.app N ≫
      (Modules.pullbackCongr wo).hom.app N ≫
      (Modules.pullbackComp (j ≫ q) x).inv.app N ≫
      (Modules.pullback (j ≫ q)).map ((Modules.pullbackPushforwardAdjunction x).counit.app M)
  simp only [Iso.inv_hom_id_app_assoc]
  have hcongr₁ :
      (Modules.pullbackCongr (Category.assoc p' i f).symm).hom.app N ≫
        (Modules.pullbackCongr (congrArg (fun m => m ≫ f) w')).hom.app N =
      (Modules.pullbackCongr he).hom.app N :=
    pullbackCongr_trans_app (Category.assoc p' i f).symm
      (congrArg (fun m => m ≫ f) w') N
  have hcongr₂ : (Modules.pullbackCongr he).hom.app N ≫
      (Modules.pullbackCongr wo').hom.app N = (Modules.pullbackCongr wo).hom.app N :=
    pullbackCongr_trans_app he wo' N
  rw [← Category.assoc (f := (Modules.pullbackCongr (Category.assoc p' i f).symm).hom.app N),
    hcongr₁, ← Category.assoc (f := (Modules.pullbackCongr he).hom.app N), hcongr₂]

set_option maxHeartbeats 185000 in
private theorem baseChangeAll {P X T S : Scheme.{u}} [IsAffine S] [Subsingleton S]
    [CompactSpace X] {p : P ⟶ T} {q : P ⟶ X} {f : T ⟶ S} {x : X ⟶ S} [IsSeparated x]
    (h : IsPullback p q f x) (hf : IsField Γ(S, ⊤)) (M : X.Modules) (hM : IsLineBundle M) :
    IsIso (bc h.w M) := by
  let A := {U : T.Opens // IsAffineOpen U}
  apply isoOnBasis _ (fun U : A => U.val)
  · exact (show Set.range (fun U : A => U.val) = _ from Subtype.range_coe).symm ▸ T.isBasis_affineOpens
  intro ⟨U, hU⟩
  let i := U.ι
  let j := (p ⁻¹ᵁ U).ι
  let p' := p ∣_ U
  let N := (Modules.pushforward x).obj M
  let Q := (Modules.pullback q).obj M
  let F := (Modules.pullback f).obj N
  let H := (Modules.pushforward p).obj Q
  let hi := isPullback_morphismRestrict p U
  let ho := hi.paste_vert h
  letI : IsAffine U.toScheme := hU
  have h₁ : IsIso ((bc ho.w M).app ⊤) := affineBaseChange ho hf M hM
  haveI : IsIso (bc hi.w Q) := bc_open hi Q
  let a := (Modules.pullbackComp i f).inv.app N
  let b := (Modules.pullback i).map (bc h.w M)
  let c := bc hi.w Q
  let d := (Modules.pushforward p').map ((Modules.pullbackComp j q).hom.app M)
  have habcd : a ≫ b ≫ c ≫ d = bc ho.w M := bc_paste_open h.w hi.w ho.w M
  haveI ha : IsIso (a.app ⊤) := Modules.Hom.isIso_iff_isIso_app.mp
    ((Modules.pullbackComp i f).app N).isIso_inv ⊤
  haveI hc : IsIso (c.app ⊤) := Modules.Hom.isIso_iff_isIso_app.mp
    (show IsIso c from inferInstance) ⊤
  haveI hd : IsIso (d.app ⊤) := Modules.Hom.isIso_iff_isIso_app.mp
    (show IsIso d from inferInstance) ⊤
  have hh := congrArg (fun z => z.app ⊤) habcd
  simp only [Modules.Hom.comp_app] at hh
  haveI : IsIso (a.app ⊤ ≫ b.app ⊤ ≫ c.app ⊤ ≫ d.app ⊤) := hh.symm ▸ h₁
  haveI : IsIso (b.app ⊤ ≫ c.app ⊤ ≫ d.app ⊤) := IsIso.of_isIso_comp_left (a.app ⊤) _
  haveI : IsIso (b.app ⊤) := IsIso.of_isIso_comp_right _ (c.app ⊤ ≫ d.app ⊤)
  let u := (Modules.pullbackPushforwardAdjunction i).unit
  haveI : IsIso ((u.app F).app U) := openUnitIso i F (le_of_eq U.opensRange_ι.symm)
  haveI : IsIso ((u.app H).app U) := openUnitIso i H (le_of_eq U.opensRange_ι.symm)
  have hn := congrArg (fun z => z.app U) (u.naturality (bc h.w M))
  simp only [Functor.id_map, Functor.comp_map, Modules.Hom.comp_app, Modules.pushforward_map_app] at hn
  have htop : i ⁻¹ᵁ U = ⊤ := U.ι_preimage_self
  have hb : IsIso (b.app (i ⁻¹ᵁ U)) := htop.symm ▸ (inferInstance : IsIso (b.app ⊤))
  have hcomp : IsIso ((u.app F).app U ≫ b.app (i ⁻¹ᵁ U)) := IsIso.comp_isIso' inferInstance hb
  have hn' : (bc h.w M).app U ≫ (u.app H).app U =
      (u.app F).app U ≫ b.app (i ⁻¹ᵁ U) := hn
  haveI : IsIso ((bc h.w M).app U ≫ (u.app H).app U) := hn'.symm ▸ hcomp
  exact IsIso.of_isIso_comp_right _ ((u.app H).app U)

end

private theorem evalMap_isIso {k : Type u} [Field k] {F X : Over (Spec (.of k))}
    (hX : IsProjectiveVariety X) (L : X.left.Modules) (hL : IsLineBundle L) :
    IsIso (evalMap (F := F) L) := by
  haveI : IsSeparated X.hom := (projectiveProperties hX).1
  haveI : CompactSpace X.left := (projectiveProperties hX).2
  let S := Spec (CommRingCat.of k)
  haveI : Subsingleton S := by
    change Subsingleton (PrimeSpectrum k)
    infer_instance
  have hfield : IsField Γ(S, ⊤) :=
    MulEquiv.isField (Field.toIsField k)
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv
  have hpb : IsPullback (fst F X).left (snd F X).left F.hom X.hom :=
    IsPullback.of_hasPullback F.hom X.hom
  exact baseChangeAll hpb hfield L hL

private noncomputable def descentLeft {K B Y D : Scheme.{u}} {l r : K ⟶ B}
    {q : B ⟶ Y} (w : l ≫ q = r ≫ q) (π : Y ⟶ D) (M : Y.Modules) :
    (Modules.pushforward (q ≫ π)).obj ((Modules.pullback q).obj M) ⟶
      (Modules.pushforward ((r ≫ q) ≫ π)).obj ((Modules.pullback (r ≫ q)).obj M) :=
  restrictAlong l (q ≫ π) ((r ≫ q) ≫ π)
    ((Category.assoc l q π).symm.trans (congrArg (fun t => t ≫ π) w)) _ ≫
    (Modules.pushforward ((r ≫ q) ≫ π)).map
      (((Modules.pullbackComp l q).app M).hom ≫ ((Modules.pullbackCongr w).app M).hom)

private noncomputable def descentRight {K B Y D : Scheme.{u}} (r : K ⟶ B)
    (q : B ⟶ Y) (π : Y ⟶ D) (M : Y.Modules) :
    (Modules.pushforward (q ≫ π)).obj ((Modules.pullback q).obj M) ⟶
      (Modules.pushforward ((r ≫ q) ≫ π)).obj ((Modules.pullback (r ≫ q)).obj M) :=
  restrictAlong r (q ≫ π) ((r ≫ q) ≫ π) (Category.assoc r q π).symm _ ≫
    (Modules.pushforward ((r ≫ q) ≫ π)).map ((Modules.pullbackComp r q).app M).hom

private theorem reindex_change {A B D : Scheme.{u}} {f g : A ⟶ B} (b : B ⟶ D)
    (c : A ⟶ D) (w : f = g) (hf : f ≫ b = c) (hg : g ≫ b = c)
    {N : D.Modules} {M : B.Modules} (s : (Modules.pullback b).obj N ⟶ M) :
    reindex f b c hf s ≫ ((Modules.pullbackCongr w).app M).hom = reindex g b c hg s := by
  subst g
  have h : ((Modules.pullbackCongr (rfl : f = f)).app M).hom = 𝟙 _ := rfl
  rw [h, Category.comp_id]

private noncomputable def descentAugment {B Y D : Scheme.{u}} (q : B ⟶ Y)
    (π : Y ⟶ D) (M : Y.Modules) :
    (Modules.pushforward π).obj M ⟶
      (Modules.pushforward (q ≫ π)).obj ((Modules.pullback q).obj M) :=
  restrictAlong q π (q ≫ π) rfl M

private theorem descentAugment_comp {K B Y D : Scheme.{u}} (l : K ⟶ B) (q : B ⟶ Y)
    (π : Y ⟶ D) (M : Y.Modules) {r : K ⟶ Y} (w : l ≫ q = r) :
    descentAugment q π M ≫
      (restrictAlong l (q ≫ π) (r ≫ π)
        ((Category.assoc l q π).symm.trans (congrArg (fun t => t ≫ π) w)) _ ≫
        (Modules.pushforward (r ≫ π)).map
          (((Modules.pullbackComp l q).app M).hom ≫ ((Modules.pullbackCongr w).app M).hom)) =
      restrictAlong r π (r ≫ π) rfl M := by
  let c := r ≫ π
  let ho : l ≫ q ≫ π = c := (Category.assoc l q π).symm.trans
    (congrArg (fun t => t ≫ π) w)
  let e : (Modules.pullback π).obj ((Modules.pushforward π).obj M) ⟶ M :=
    (Modules.pullbackPushforwardAdjunction π).counit.app M
  apply ((Modules.pullbackPushforwardAdjunction c).homEquiv _ _).symm.injective
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm, restrictAlong_transpose]
  dsimp only [c]
  simp only [descentAugment, restrictAlong, Equiv.symm_apply_apply]
  change reindex l (q ≫ π) c ho (reindex q π (q ≫ π) rfl e) ≫
      (((Modules.pullbackComp l q).app M).hom ≫ ((Modules.pullbackCongr w).app M).hom)
      = reindex r π c rfl e
  rw [← Category.assoc]
  have hh := reindex_twice l q π (q ≫ π) c rfl ho e
  rw [hh]
  exact reindex_change π c w _ rfl e

private theorem descentAugment_condition {K B Y D : Scheme.{u}} {l r : K ⟶ B} {q : B ⟶ Y}
    (w : l ≫ q = r ≫ q) (π : Y ⟶ D) (M : Y.Modules) :
    descentAugment q π M ≫ descentLeft w π M =
      descentAugment q π M ≫ descentRight r q π M := by
  rw [descentLeft, descentAugment_comp l q π M w]
  have h := descentAugment_comp r q π M (rfl : r ≫ q = r ≫ q)
  have he : ((Modules.pullbackCongr (rfl : r ≫ q = r ≫ q)).app M).hom = 𝟙 _ := rfl
  rw [he, Category.comp_id] at h
  exact h.symm

section

open Opposite TopologicalSpace

private theorem restrictAlong_formula {A B D : Scheme.{u}} (f : A ⟶ B) (b : B ⟶ D)
    (c : A ⟶ D) (h : f ≫ b = c) (M : B.Modules) :
    restrictAlong f b c h M =
      (Modules.pushforward b).map ((Modules.pullbackPushforwardAdjunction f).unit.app M) ≫
        (Modules.pushforwardComp f b).hom.app _ ≫
        (Modules.pushforwardCongr h).hom.app _ := by
  change (Modules.pullbackPushforwardAdjunction c).homEquiv _ _
      ((Modules.pullbackCongr h.symm).hom.app _ ≫
        ((Modules.pullbackComp f b).inv.app _ ≫
          (Modules.pullback f).map ((Modules.pullbackPushforwardAdjunction b).counit.app M))) = _
  rw [adjoint_congr h.symm]
  have hh := reindex_adjoint f b
    ((Modules.pullback f).map ((Modules.pullbackPushforwardAdjunction b).counit.app M))
  simp only [Functor.id_obj, Iso.app_inv] at hh ⊢
  rw [hh]
  have he := adjoint_eps f b M
  dsimp only [Functor.id_obj] at he
  rw [he]
  simp only [Category.assoc]

section

set_option maxHeartbeats 150000 in
private theorem restrictAlong_eval {A B D : Scheme.{u}} (f : A ⟶ B) (b : B ⟶ D)
    (c : A ⟶ D) (h : f ≫ b = c) (M : B.Modules)
    (U : D.Opens) (s : Γ(M, b ⁻¹ᵁ U)) :
    (restrictAlong f b c h M).app U s =
      ((Modules.pullback f).obj M).presheaf.map
        (eqToHom (congrArg (fun m : A ⟶ D => m ⁻¹ᵁ U) h.symm)).op
        (((Modules.pullbackPushforwardAdjunction f).unit.app M).app (b ⁻¹ᵁ U) s) := by
  rw [restrictAlong_formula]
  simp only [Modules.Hom.comp_app, Modules.pushforward_map_app, pushforwardComp_hom_app_app,
    pushforwardCongr_hom_app_app]
  let P := (Modules.pullback f).obj M
  let V := f ⁻¹ᵁ (b ⁻¹ᵁ U)
  let W := c ⁻¹ᵁ U
  let j : Γ(M, b ⁻¹ᵁ U) ⟶ Γ(P, V) :=
    ((Modules.pullbackPushforwardAdjunction f).unit.app M).app (b ⁻¹ᵁ U)
  change (j ≫ (𝟙 Γ(P, V) ≫ P.presheaf.map (eqToHom _).op)) s = _
  rw [Category.id_comp, ConcreteCategory.comp_apply]
  rfl

set_option maxHeartbeats 150000 in
private theorem restrictAlong_smul {A B D : Scheme.{u}} (f : A ⟶ B) (b : B ⟶ D)
    (c : A ⟶ D) (h : f ≫ b = c) (M : B.Modules)
    (U : D.Opens) (t : Γ(B, b ⁻¹ᵁ U)) (s : Γ(M, b ⁻¹ᵁ U)) :
    (restrictAlong f b c h M).app U (t • s) =
      f.appLE (b ⁻¹ᵁ U) (c ⁻¹ᵁ U)
        ((congrArg (fun m : A ⟶ D => m ⁻¹ᵁ U) h.symm).le) t •
        (show Γ((Modules.pullback f).obj M, c ⁻¹ᵁ U) from
          (restrictAlong f b c h M).app U s) := by
  subst c
  let V := b ⁻¹ᵁ U
  let P := (Modules.pullback f).obj M
  let W := f ⁻¹ᵁ V
  have eq (v : Γ(M, V)) :
      (restrictAlong f b (f ≫ b) rfl M).app U v =
        ((Modules.pullbackPushforwardAdjunction f).unit.app M).app V v := by
    refine (restrictAlong_eval f b (f ≫ b) rfl M U v).trans ?_
    let z : Γ(P,W) := ((Modules.pullbackPushforwardAdjunction f).unit.app M).app V v
    change P.presheaf.map (𝟙 (op W)) z = z
    exact congrArg (fun m : Γ(P,W) ⟶ Γ(P,W) => m z) (P.presheaf.map_id (op W))
  have hr : f.appLE V W le_rfl = f.app V := f.appLE_eq_app (U := V)
  change (restrictAlong f b (f ≫ b) rfl M).app U (t • s) =
    f.appLE V W le_rfl t • (show Γ(P,W) from (restrictAlong f b (f ≫ b) rfl M).app U s)
  rw [eq, eq, hr]
  exact Modules.Hom.app_smul ((Modules.pullbackPushforwardAdjunction f).unit.app M) t s

set_option maxHeartbeats 150000 in
private theorem descendAugment_eval {B Y D : Scheme.{u}} (q : B ⟶ Y) (π : Y ⟶ D)
    (M : Y.Modules) (U : D.Opens) (s : Γ(M, π ⁻¹ᵁ U)) :
    (descentAugment q π M).app U s =
      ((Modules.pullbackPushforwardAdjunction q).unit.app M).app (π ⁻¹ᵁ U) s := by
  refine (restrictAlong_eval q π (q ≫ π) rfl M U s).trans ?_
  let P := (Modules.pullback q).obj M
  let W := q ⁻¹ᵁ (π ⁻¹ᵁ U)
  let z : Γ(P,W) := ((Modules.pullbackPushforwardAdjunction q).unit.app M).app (π ⁻¹ᵁ U) s
  change P.presheaf.map (𝟙 (op W)) z = z
  exact congrArg (fun m : Γ(P,W) ⟶ Γ(P,W) => m z) (P.presheaf.map_id (op W))

set_option maxHeartbeats 150000 in
private theorem descentLeft_smul {K B Y D : Scheme.{u}} {l r : K ⟶ B}
    {q : B ⟶ Y} (w : l ≫ q = r ≫ q) (π : Y ⟶ D) (M : Y.Modules)
    (U : D.Opens) (t : Γ(B, q ⁻¹ᵁ (π ⁻¹ᵁ U)))
    (s : Γ((Modules.pullback q).obj M, q ⁻¹ᵁ (π ⁻¹ᵁ U))) :
    (descentLeft w π M).app U (t • s) =
      l.appLE (q ⁻¹ᵁ (π ⁻¹ᵁ U)) (r ⁻¹ᵁ (q ⁻¹ᵁ (π ⁻¹ᵁ U)))
        ((congrArg (fun m : K ⟶ Y => m ⁻¹ᵁ (π ⁻¹ᵁ U)) w.symm).le) t •
        (show Γ((Modules.pullback (r ≫ q)).obj M, r ⁻¹ᵁ (q ⁻¹ᵁ (π ⁻¹ᵁ U))) from
          (descentLeft w π M).app U s) := by
  let F := restrictAlong l (q ≫ π) ((r ≫ q) ≫ π)
    ((Category.assoc l q π).symm.trans (congrArg (fun t => t ≫ π) w))
    ((Modules.pullback q).obj M)
  let J := ((Modules.pullbackComp l q).app M).hom ≫ ((Modules.pullbackCongr w).app M).hom
  let W := r ⁻¹ᵁ (q ⁻¹ᵁ (π ⁻¹ᵁ U))
  let V := q ⁻¹ᵁ (π ⁻¹ᵁ U)
  let z := l.appLE V W ((congrArg (fun m : K ⟶ Y => m ⁻¹ᵁ (π ⁻¹ᵁ U)) w.symm).le) t
  have hs := restrictAlong_smul l (q ≫ π) ((r ≫ q) ≫ π)
    ((Category.assoc l q π).symm.trans (congrArg (fun t => t ≫ π) w)) ((Modules.pullback q).obj M) U t s
  change J.app W (F.app U (t • s)) = z • J.app W (F.app U s)
  exact (congrArg (fun v : Γ((Modules.pullback l).obj ((Modules.pullback q).obj M), W) => J.app W v) hs).trans (Modules.Hom.app_smul J z _)

set_option maxHeartbeats 150000 in
private theorem descentRight_smul {K B Y D : Scheme.{u}} (r : K ⟶ B)
    (q : B ⟶ Y) (π : Y ⟶ D) (M : Y.Modules)
    (U : D.Opens) (t : Γ(B, q ⁻¹ᵁ (π ⁻¹ᵁ U)))
    (s : Γ((Modules.pullback q).obj M, q ⁻¹ᵁ (π ⁻¹ᵁ U))) :
    (descentRight r q π M).app U (t • s) =
      r.app (q ⁻¹ᵁ (π ⁻¹ᵁ U)) t • (show Γ((Modules.pullback (r ≫ q)).obj M, r ⁻¹ᵁ (q ⁻¹ᵁ (π ⁻¹ᵁ U))) from
          (descentRight r q π M).app U s) := by
  let F := restrictAlong r (q ≫ π) ((r ≫ q) ≫ π)
    (Category.assoc r q π).symm ((Modules.pullback q).obj M)
  let J := ((Modules.pullbackComp r q).app M).hom
  let W := r ⁻¹ᵁ (q ⁻¹ᵁ (π ⁻¹ᵁ U))
  let V := q ⁻¹ᵁ (π ⁻¹ᵁ U)
  have hs := restrictAlong_smul r (q ≫ π) ((r ≫ q) ≫ π) (Category.assoc r q π).symm ((Modules.pullback q).obj M) U t s
  change F.app U (t • s) = r.appLE V W le_rfl t •
    (show Γ((Modules.pullback r).obj ((Modules.pullback q).obj M), W) from F.app U s) at hs
  rw [r.appLE_eq_app (U := V)] at hs
  change J.app W (F.app U (t • s)) = r.app V t • J.app W (F.app U s)
  exact (congrArg (fun v : Γ((Modules.pullback r).obj ((Modules.pullback q).obj M), W) => J.app W v) hs).trans (Modules.Hom.app_smul J _ _)

end

section

set_option maxHeartbeats 200000 in
private theorem descentSectionUnique {K B Y D : Scheme.{u}} {l r : K ⟶ B} {q : B ⟶ Y}
    [Flat q] [Surjective q] [LocallyOfFinitePresentation q] (h : IsPullback l r q q)
    (π : Y ⟶ D) (M : Y.Modules) (U : D.Opens) (v : Γ(M, π ⁻¹ᵁ U))
    (hY : Function.Bijective (fun t : Γ(Y, π ⁻¹ᵁ U) => t • v))
    (hB : Function.Bijective (fun t : Γ(B, q ⁻¹ᵁ (π ⁻¹ᵁ U)) =>
      t • unitSection q M (π ⁻¹ᵁ U) v))
    (hK : Function.Bijective (fun t : Γ(K, (r ≫ q) ⁻¹ᵁ (π ⁻¹ᵁ U)) =>
      t • unitSection (r ≫ q) M (π ⁻¹ᵁ U) v))
    (s : Γ((Modules.pullback q).obj M, q ⁻¹ᵁ (π ⁻¹ᵁ U)))
    (hs : (descentLeft h.w π M).app U s = (descentRight r q π M).app U s) :
    ∃! t : Γ(M, π ⁻¹ᵁ U), (descentAugment q π M).app U t = s := by
  let V := π ⁻¹ᵁ U
  let b := unitSection q M V v
  let c := unitSection (r ≫ q) M V v
  let Q : Γ(M, V) → Γ((Modules.pullback q).obj M, q ⁻¹ᵁ V) :=
    fun t => (descentAugment q π M).app U t
  let L : Γ((Modules.pullback q).obj M, q ⁻¹ᵁ V) →
      Γ((Modules.pullback (r ≫ q)).obj M, (r ≫ q) ⁻¹ᵁ V) :=
    fun t => (descentLeft h.w π M).app U t
  let R' : Γ((Modules.pullback q).obj M, q ⁻¹ᵁ V) →
      Γ((Modules.pullback (r ≫ q)).obj M, (r ≫ q) ⁻¹ᵁ V) :=
    fun t => (descentRight r q π M).app U t
  have hleft : L b = c := by
    have hh := congrArg (fun g => g.app U v) (descentAugment_comp l q π M h.w)
    change (descentAugment q π M ≫ descentLeft h.w π M).app U v =
      (descentAugment (r ≫ q) π M).app U v at hh
    rw [Modules.Hom.comp_app] at hh
    change L ((descentAugment q π M).app U v) = (descentAugment (r ≫ q) π M).app U v at hh
    rw [descendAugment_eval q, descendAugment_eval (r ≫ q)] at hh
    exact hh
  have hright : R' b = c := by
    have hh := congrArg (fun g => g.app U v) (descentAugment_condition h.w π M)
    rw [Modules.Hom.comp_app, Modules.Hom.comp_app] at hh
    change L ((descentAugment q π M).app U v) =
      R' ((descentAugment q π M).app U v) at hh
    rw [descendAugment_eval] at hh
    exact hh.symm.trans hleft
  have hQ (t : Γ(Y,V)) : Q (t • v) = q.app V t • b := by
    change (descentAugment q π M).app U (t • v) = q.app V t • b
    rw [descendAugment_eval]
    exact Modules.Hom.app_smul ((Modules.pullbackPushforwardAdjunction q).unit.app M) t v
  have hL (t : Γ(B,q ⁻¹ᵁ V)) :
      L (t • b) = l.appLE (q ⁻¹ᵁ V) ((r ≫ q) ⁻¹ᵁ V) (restrictKernelPreimage h V).le t • c := by
    rw [← hleft]
    exact descentLeft_smul h.w π M U t b
  have hR (t : Γ(B,q ⁻¹ᵁ V)) : R' (t • b) = (show Γ(K,(r ≫ q) ⁻¹ᵁ V) from r.app (q ⁻¹ᵁ V) t) • c := by
    rw [← hright]
    exact descentRight_smul r q π M U t b
  exact @descentByGenerator Γ(Y,V) Γ(B,q ⁻¹ᵁ V) Γ(K,(r ≫ q) ⁻¹ᵁ V)
    Γ(M,V) Γ((Modules.pullback q).obj M,q ⁻¹ᵁ V)
      Γ((Modules.pullback (r ≫ q)).obj M,(r ≫ q) ⁻¹ᵁ V) _ _ _
    (q.app V) (l.appLE (q ⁻¹ᵁ V) ((r ≫ q) ⁻¹ᵁ V) (restrictKernelPreimage h V).le)
    (r.app (q ⁻¹ᵁ V)) Q L R' v b c hY hB hK.injective hQ hL hR (ringSectionsDescend h V) s hs

end

set_option maxHeartbeats 100000 in
private theorem descentAtPreimage {K B Y D : Scheme.{u}} {l r : K ⟶ B} {q : B ⟶ Y}
    (w : l ≫ q = r ≫ q) (π : Y ⟶ D) (M : Y.Modules) (U : D.Opens)
    (s : Γ((Modules.pullback q).obj M, q ⁻¹ᵁ (π ⁻¹ᵁ U))) :
    (descentLeft w π M).app U s = (descentLeft w (𝟙 Y) M).app (π ⁻¹ᵁ U) s := by
  let V := π ⁻¹ᵁ U
  let W := (r ≫ q) ⁻¹ᵁ V
  let J := ((Modules.pullbackComp l q).app M).hom ≫ ((Modules.pullbackCongr w).app M).hom
  let w₀ := (Category.assoc l q π).symm.trans (congrArg (fun t => t ≫ π) w)
  let w₁ := (Category.assoc l q (𝟙 Y)).symm.trans (congrArg (fun t => t ≫ 𝟙 Y) w)
  change J.app W ((restrictAlong l (q ≫ π) ((r ≫ q) ≫ π) w₀ _).app U s) =
    J.app W ((restrictAlong l (q ≫ 𝟙 Y) ((r ≫ q) ≫ 𝟙 Y) w₁ _).app V s)
  apply congrArg (fun v : Γ((Modules.pullback l).obj ((Modules.pullback q).obj M), W) => J.app W v)
  refine (restrictAlong_eval l (q ≫ π) ((r ≫ q) ≫ π) w₀ _ U s).trans ?_
  refine Eq.trans ?_ (restrictAlong_eval l (q ≫ 𝟙 Y) ((r ≫ q) ≫ 𝟙 Y) w₁ _ V s).symm
  rfl

set_option maxHeartbeats 100000 in
private theorem descentRightAtPreimage {K B Y D : Scheme.{u}} {r : K ⟶ B} {q : B ⟶ Y}
    (π : Y ⟶ D) (M : Y.Modules) (U : D.Opens)
    (s : Γ((Modules.pullback q).obj M, q ⁻¹ᵁ (π ⁻¹ᵁ U))) :
    (descentRight r q π M).app U s = (descentRight r q (𝟙 Y) M).app (π ⁻¹ᵁ U) s := by
  let V := π ⁻¹ᵁ U
  let W := (r ≫ q) ⁻¹ᵁ V
  let J := ((Modules.pullbackComp r q).app M).hom
  change J.app W ((restrictAlong r (q ≫ π) ((r ≫ q) ≫ π) (Category.assoc r q π).symm _).app U s) =
    J.app W ((restrictAlong r (q ≫ 𝟙 Y) ((r ≫ q) ≫ 𝟙 Y)
      (Category.assoc r q (𝟙 Y)).symm _).app V s)
  apply congrArg (fun v : Γ((Modules.pullback r).obj ((Modules.pullback q).obj M), W) => J.app W v)
  refine (restrictAlong_eval r (q ≫ π) ((r ≫ q) ≫ π) (Category.assoc r q π).symm _ U s).trans ?_
  refine Eq.trans ?_ (restrictAlong_eval r (q ≫ 𝟙 Y) ((r ≫ q) ≫ 𝟙 Y)
    (Category.assoc r q (𝟙 Y)).symm _ V s).symm
  rfl

private noncomputable def descentForkEval {K B Y D : Scheme.{u}} {l r : K ⟶ B} {q : B ⟶ Y}
    (w : l ≫ q = r ≫ q) (π : Y ⟶ D) (M : Y.Modules) (U : D.Opens)
    (hu : ∀ s : Γ((Modules.pullback q).obj M, q ⁻¹ᵁ (π ⁻¹ᵁ U)),
      (descentLeft w π M).app U s = (descentRight r q π M).app U s →
      ∃! t : Γ(M, π ⁻¹ᵁ U), (descentAugment q π M).app U t = s) :
    IsLimit (((Modules.toPresheaf D) ⋙ (evaluation _ Ab).obj (op U)).mapCone
      (Fork.ofι _ (descentAugment_condition w π M))) := by
  let H := (Modules.toPresheaf D) ⋙ (evaluation _ Ab).obj (op U)
  apply (isLimitMapConeForkEquiv H (descentAugment_condition w π M)).2
  let G := forget Ab.{u}
  haveI : PreservesLimitsOfShape WalkingParallelPair G := by
      letI : PreservesLimitsOfSize.{0, 0} (forget Ab.{u}) :=
        preservesSmallestLimits_of_preservesLimits _
      dsimp only [G]
      infer_instance
  haveI : ReflectsLimitsOfSize.{0, 0} G := reflectsLimits_of_reflectsIsomorphisms
  refine isLimitOfIsLimitForkMap G _ ?_
  apply Types.typeEqualizerOfUnique
  exact hu

set_option maxHeartbeats 200000 in
private theorem descentOnY {K B Y : Scheme.{u}} {l r : K ⟶ B} {q : B ⟶ Y}
    [Flat q] [Surjective q] [LocallyOfFinitePresentation q]
    (h : IsPullback l r q q) (M : Y.Modules) (hM : IsLineBundle M) :
    IsIso (equalizer.lift _ (descentAugment_condition h.w (𝟙 Y) M)) := by
  let B₀ := {U : Y.Opens // IsAffineOpen U ∧ Nonempty
    ((Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)}
  apply isoOnBasis _ (fun U : B₀ => U.val)
  · exact (show Set.range (fun U : B₀ => U.val) = _ from Subtype.range_coe).symm ▸ trivialAffineBasis hM
  intro ⟨U, hU, ⟨i⟩⟩
  obtain ⟨v, hv, hvg⟩ := localGenerator M U i
  have huniq (s : Γ((Modules.pullback q).obj M, q ⁻¹ᵁ U))
      (hs : (descentLeft h.w (𝟙 Y) M).app U s = (descentRight r q (𝟙 Y) M).app U s) :
      ∃! t : Γ(M, U), (descentAugment q (𝟙 Y) M).app U t = s :=
    descentSectionUnique h (𝟙 Y) M U v hvg (localPullGenerator q M U i v hv)
      (localPullGenerator (r ≫ q) M U i v hv) s hs
  let H := (Modules.toPresheaf Y) ⋙ (evaluation _ Ab).obj (op U)
  haveI : PreservesLimitsOfShape WalkingParallelPair H := by
    letI : PreservesLimitsOfSize.{0, 0} (Modules.toPresheaf Y) :=
      preservesSmallestLimits_of_preservesLimits (Modules.toPresheaf Y)
    letI : PreservesLimitsOfSize.{0, 0} ((evaluation Y.Opensᵒᵖ Ab).obj (op U)) :=
      preservesSmallestLimits_of_preservesLimits _
    dsimp only [H]
    infer_instance
  let c := Fork.ofι _ (descentAugment_condition h.w (𝟙 Y) M)
  let e := Fork.ofι (equalizer.ι (descentLeft h.w (𝟙 Y) M) (descentRight r q (𝟙 Y) M))
    (equalizer.condition _ _)
  let h₁ : IsLimit (H.mapCone c) := descentForkEval h.w (𝟙 Y) M U huniq
  let h₂ : IsLimit (H.mapCone e) := isLimitOfPreserves H (equalizerIsEqualizer _ _)
  let j := h₁.conePointUniqueUpToIso h₂
  have hj : j.hom = H.map (equalizer.lift _ (descentAugment_condition h.w (𝟙 Y) M)) := by
    apply h₂.hom_ext
    intro a
    have hh := h₂.fac (H.mapCone c) a
    change j.hom ≫ (H.mapCone e).π.app a = _ at hh
    rw [hh]
    change H.map (c.π.app a) = H.map _ ≫ H.map (e.π.app a)
    rw [← H.map_comp]
    congr 1
    cases a
    · exact (equalizer.lift_ι _ _).symm
    · simp [c, e, Fork.ofι]
  change IsIso (H.map (equalizer.lift _ (descentAugment_condition h.w (𝟙 Y) M)))
  rw [← hj]
  exact j.isIso_hom

set_option maxHeartbeats 200000 in
private theorem descentAllOpens {K B Y D : Scheme.{u}} {l r : K ⟶ B} {q : B ⟶ Y}
    [Flat q] [Surjective q] [LocallyOfFinitePresentation q]
    (h : IsPullback l r q q) (π : Y ⟶ D) (M : Y.Modules) (hM : IsLineBundle M) :
    Nonempty ((Modules.pushforward π).obj M ≅
      equalizer (descentLeft h.w π M) (descentRight r q π M)) := by
  haveI := descentOnY h M hM
  let F := Modules.toPresheaf D
  haveI : PreservesLimitsOfSize.{0, 0} F := preservesSmallestLimits_of_preservesLimits F
  haveI : ReflectsLimitsOfSize.{0, 0} F := reflectsLimits_of_reflectsIsomorphisms
  let c := Fork.ofι _ (descentAugment_condition h.w π M)
  have hc : IsLimit c := by
    apply isLimitOfReflects F
    apply evaluationJointlyReflectsLimits
    intro U
    change IsLimit (((Modules.toPresheaf D) ⋙ (evaluation _ Ab).obj U).mapCone c)
    apply descentForkEval h.w π M U.unop
    intro s hs
    let V := π ⁻¹ᵁ U.unop
    let H := (Modules.toPresheaf Y) ⋙ (evaluation _ Ab).obj (op V)
    haveI : PreservesLimitsOfShape WalkingParallelPair H := by
      letI : PreservesLimitsOfSize.{0, 0} (Modules.toPresheaf Y) :=
        preservesSmallestLimits_of_preservesLimits (Modules.toPresheaf Y)
      letI : PreservesLimitsOfSize.{0, 0} ((evaluation Y.Opensᵒᵖ Ab).obj (op V)) :=
        preservesSmallestLimits_of_preservesLimits _
      dsimp only [H]
      infer_instance
    let G := H ⋙ forget Ab.{u}
    haveI : PreservesLimitsOfShape WalkingParallelPair G := by
      letI : PreservesLimitsOfSize.{0, 0} (forget Ab.{u}) :=
        preservesSmallestLimits_of_preservesLimits _
      dsimp only [G]
      infer_instance
    let cY := Fork.ofι _ (descentAugment_condition h.w (𝟙 Y) M)
    let eY := Fork.ofι (equalizer.ι (descentLeft h.w (𝟙 Y) M) (descentRight r q (𝟙 Y) M))
      (equalizer.condition _ _)
    let m := equalizer.lift _ (descentAugment_condition h.w (𝟙 Y) M)
    have hm : m ≫ eY.ι = cY.ι := equalizer.lift_ι _ _
    have hcY : IsLimit cY :=
      (Fork.isLimitEquivOfIsos cY eY (Iso.refl _) (Iso.refl _) (asIso m)
        (by simp) (by simp) (hm.trans (Category.comp_id _).symm)).2 (equalizerIsEqualizer _ _)
    let hg := (isLimitMapConeForkEquiv G (descentAugment_condition h.w (𝟙 Y) M)).1
      (isLimitOfPreserves G hcY)
    have hs' : (descentLeft h.w (𝟙 Y) M).app V s = (descentRight r q (𝟙 Y) M).app V s :=
      (descentAtPreimage h.w π M U.unop s).symm.trans (hs.trans (descentRightAtPreimage π M U.unop s))
    obtain ⟨t, ht, hu⟩ := Types.unique_of_type_equalizer _ _ hg s hs'
    refine ⟨t, ?_, ?_⟩
    · exact (descendAugment_eval q π M U.unop t).trans ((descendAugment_eval q (𝟙 Y) M V t).symm.trans ht)
    · intro t' ht'
      apply hu
      exact (descendAugment_eval q (𝟙 Y) M V t').trans ((descendAugment_eval q π M U.unop t').symm.trans ht')
  exact ⟨hc.conePointUniqueUpToIso (limit.isLimit _)⟩

end

private theorem descentEqualizer {K B Y D : Scheme.{u}} {l r : K ⟶ B} {q : B ⟶ Y}
    [Flat q] [Surjective q] [LocallyOfFinitePresentation q]
    (h : IsPullback l r q q) (π : Y ⟶ D) (M : Y.Modules) (hM : IsLineBundle M) :
    Nonempty ((Modules.pushforward π).obj M ≅
      equalizer (descentLeft h.w π M) (descentRight r q π M)) := by
  exact descentAllOpens h π M hM

private noncomputable def eqIso {V : Type*} [Category V] {A B A' B' : V}
    {f g : A ⟶ B} {f' g' : A' ⟶ B'} [HasEqualizer f g] [HasEqualizer f' g']
    (a : A ≅ A') (b : B ≅ B') (hf : f ≫ b.hom = a.hom ≫ f')
    (hg : g ≫ b.hom = a.hom ≫ g') : equalizer f g ≅ equalizer f' g' := by
  have hf' : a.inv ≫ f = f' ≫ b.inv := by
    rw [← cancel_mono b.hom, Category.assoc, hf]
    simp
  have hg' : a.inv ≫ g = g' ≫ b.inv := by
    rw [← cancel_mono b.hom, Category.assoc, hg]
    simp
  refine ⟨equalizer.lift (equalizer.ι f g ≫ a.hom) ?_,
    equalizer.lift (equalizer.ι f' g' ≫ a.inv) ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← hf, ← hg, ← Category.assoc, ← Category.assoc,
      equalizer.condition]
  · rw [Category.assoc, Category.assoc, hf', hg', ← Category.assoc, ← Category.assoc,
      equalizer.condition]
  · apply equalizer.hom_ext
    simp
  · apply equalizer.hom_ext
    simp

section

open Opposite TopologicalSpace

section

set_option maxHeartbeats 50000 in
private theorem comparisonArrow {S : Scheme.{u}} {F X C B T : Over S}
    (p : F ⟶ C) (o : T ⟶ B) (f : B ⟶ F) (x : B ⟶ X)
    {f' : T ⟶ F} {x' : T ⟶ X} (hf : o ≫ f = f') (hx : o ≫ x = x')
    (L : X.left.Modules) (b : B.left ⟶ C.left) (c : T.left ⟶ C.left)
    (hb : f.left ≫ p.left = b) (ho : o.left ≫ b = c) (hc : f'.left ≫ p.left = c)
    {N : B.left.Modules} {P : T.left.Modules}
    (s : (Modules.pullback x.left).obj L ⟶ N) (t : (Modules.pullback o.left).obj N ⟶ P)
    (v : (Modules.pullback x'.left).obj L ⟶ P)
    (hv : ((Modules.pullbackComp o.left x.left).app L).inv ≫
        (Modules.pullback o.left).map s ≫ t =
      ((Modules.pullbackCongr (congrArg (fun j : T ⟶ X => j.left) hx)).app L).hom ≫ v) :
    evaluatedRestriction p f x L b hb s ≫
        (restrictAlong o.left b c ho N ≫ (Modules.pushforward c).map t) =
      evaluatedRestriction p f' x' L c hc v := by
  subst f'
  subst x'
  rw [evaluatedRestriction_reindex, hv]
  have ht : ((Modules.pullbackCongr
      (rfl : (o ≫ x).left = (o ≫ x).left)).app L).hom = 𝟙 _ := by
    simp [Modules.pullbackCongr]
  rw [ht, Category.id_comp]

set_option maxHeartbeats 50000 in
private theorem comparisonTransport {S : Scheme.{u}} {F X C T : Over S}
    (p : F ⟶ C) (f : T ⟶ F) (x : T ⟶ X) (L : X.left.Modules)
    (b c : T.left ⟶ C.left) (hb : f.left ≫ p.left = b) (hc : b = c)
    {P Q : T.left.Modules} (s : (Modules.pullback x.left).obj L ⟶ P) (j : P ≅ Q) :
    evaluatedRestriction p f x L b hb s ≫
        (((Modules.pushforward b).mapIso j ≪≫ (Modules.pushforwardCongr hc).app Q).hom) =
      evaluatedRestriction p f x L c (hb.trans hc) (s ≫ j.hom) := by
  change evaluatedRestriction p f x L b hb s ≫
      ((Modules.pushforward b).map j.hom ≫ (Modules.pushforwardCongr hc).hom.app Q) = _
  rw [← Category.assoc, evaluatedRestriction_postcomp, evaluatedRestriction_transport]

set_option maxHeartbeats 50000 in
private theorem comparisonSquare {S : Scheme.{u}} {F X C B T : Over S}
    (p : F ⟶ C) (o : T ⟶ B) (f : B ⟶ F) (x : B ⟶ X)
    {f' : T ⟶ F} {x' : T ⟶ X} (hf : o ≫ f = f') (hx : o ≫ x = x')
    (L : X.left.Modules) (b' : B.left ⟶ C.left) (c c' : T.left ⟶ C.left)
    (hb' : f.left ≫ p.left = b') (ho : o.left ≫ b' = c')
    (hc : f'.left ≫ p.left = c) (hw : c = c')
    {N : B.left.Modules} {P Q : T.left.Modules}
    (s : (Modules.pullback x.left).obj L ⟶ N) (t : (Modules.pullback o.left).obj N ⟶ Q)
    (v : (Modules.pullback x'.left).obj L ⟶ P) (j : P ≅ Q)
    (hv : ((Modules.pullbackComp o.left x.left).app L).inv ≫
        (Modules.pullback o.left).map s ≫ t =
      ((Modules.pullbackCongr (congrArg (fun j : T ⟶ X => j.left) hx)).app L).hom ≫
        (v ≫ j.hom)) :
    evaluatedRestriction p f' x' L c hc v ≫
        (((Modules.pushforward c).mapIso j ≪≫ (Modules.pushforwardCongr hw).app Q).hom) =
      evaluatedRestriction p f x L b' hb' s ≫
        (restrictAlong o.left b' c' ho N ≫ (Modules.pushforward c').map t) :=
  (comparisonTransport p f' x' L c c' hc hw v j).trans
    (comparisonArrow p o f x hf hx L b' c' hb' ho (hc.trans hw) s t (v ≫ j.hom) hv).symm

set_option maxHeartbeats 50000 in
private theorem comparisonPull {K B X Y : Scheme.{u}} (l : K ⟶ B) (z : B ⟶ X)
    (q : B ⟶ Y) {q' : K ⟶ Y} (w : l ≫ q = q')
    {L : X.Modules} {M : Y.Modules}
    (s : (Modules.pullback z).obj L ≅ (Modules.pullback q).obj M) :
    ((Modules.pullbackComp l z).app L).inv ≫ (Modules.pullback l).map s.hom ≫
        ((Modules.pullbackComp l q).app M).hom ≫ ((Modules.pullbackCongr w).app M).hom =
      (pullIso l z q s).hom ≫ ((Modules.pullbackCongr w).app M).hom := by
  change _ = (((Modules.pullbackComp l z).app L).inv ≫
      (Modules.pullback l).map s.hom ≫ ((Modules.pullbackComp l q).app M).hom) ≫ _
  simp only [Category.assoc]

set_option maxHeartbeats 50000 in
private theorem compatibilityAlgebra {W : Type*} [Category W] {D E H J K T : W}
    (il : D ≅ E) (A : E ≅ H) (it : J ≅ H) (Tl : D ≅ K) (ω : K ≅ T) (Tt : J ≅ T)
    (h : Tl.hom ≫ ω.hom = (il ≪≫ A ≪≫ it.symm).hom ≫ Tt.hom) :
    A.inv ≫ (il.symm ≪≫ Tl ≪≫ ω).hom = it.inv ≫ Tt.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at h ⊢
  rw [h]
  simp only [Iso.inv_hom_id_assoc]

set_option maxHeartbeats 50000 in
private theorem comparisonLeftAlgebra {W : Type*} [Category W] {D E K T : W}
    (il : D ≅ E) (Tl : D ≅ K) (ω : K ≅ T) :
    Tl.hom ≫ ω.hom = il.hom ≫ (𝟙 E ≫ (il.symm ≪≫ Tl ≪≫ ω).hom) := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.id_comp, Iso.hom_inv_id_assoc]

set_option maxHeartbeats 50000 in
private theorem comparisonRightAlgebra {W : Type*} [Category W] {J H E T : W}
    (it : J ≅ H) (A : E ≅ H) (i : E ≅ T) (Tt : J ≅ T)
    (h : A.inv ≫ i.hom = it.inv ≫ Tt.hom) :
    Tt.hom = it.hom ≫ (A.inv ≫ i.hom) := by
  rw [h, Iso.hom_inv_id_assoc]

set_option maxHeartbeats 50000 in
private theorem comparisonDescentLeft {S : Scheme.{u}} {F X C B T : Over S}
    (p : F ⟶ C) (l t : T ⟶ B) (f : B ⟶ F) (x : B ⟶ X)
    {f' : T ⟶ F} {x' : T ⟶ X} (hf : l ≫ f = f') (hx : l ≫ x = x')
    {Y : Scheme.{u}} (q : B.left ⟶ Y) (π : Y ⟶ C.left)
    (w : l.left ≫ q = t.left ≫ q) (L : X.left.Modules) (M : Y.Modules)
    (b : T.left ⟶ C.left) (hb : f.left ≫ p.left = q ≫ π) (hc : f'.left ≫ p.left = b)
    (hw : b = (t.left ≫ q) ≫ π)
    {P : T.left.Modules}
    (s : (Modules.pullback x.left).obj L ⟶ (Modules.pullback q).obj M)
    (v : (Modules.pullback x'.left).obj L ⟶ P)
    (j : P ≅ (Modules.pullback (t.left ≫ q)).obj M)
    (hv : ((Modules.pullbackComp l.left x.left).app L).inv ≫ (Modules.pullback l.left).map s ≫
        (((Modules.pullbackComp l.left q).app M).hom ≫ ((Modules.pullbackCongr w).app M).hom) =
      ((Modules.pullbackCongr (congrArg (fun o : T ⟶ X => o.left) hx)).app L).hom ≫
        (v ≫ j.hom)) :
    evaluatedRestriction p f' x' L b hc v ≫
        (((Modules.pushforward b).mapIso j ≪≫ (Modules.pushforwardCongr hw).app _).hom) =
      evaluatedRestriction p f x L (q ≫ π) hb s ≫ descentLeft w π M := by
  exact comparisonSquare p l f x hf hx L (q ≫ π) b ((t.left ≫ q) ≫ π) hb
      ((Category.assoc l.left q π).symm.trans (congrArg (fun o => o ≫ π) w)) hc hw
      s _ v j hv

set_option maxHeartbeats 50000 in
private theorem comparisonDescentRight {S : Scheme.{u}} {F X C B T : Over S}
    (p : F ⟶ C) (t : T ⟶ B) (f : B ⟶ F) (x : B ⟶ X)
    {f' : T ⟶ F} {x' : T ⟶ X} (hf : t ≫ f = f') (hx : t ≫ x = x')
    {Y : Scheme.{u}} (q : B.left ⟶ Y) (π : Y ⟶ C.left)
    (L : X.left.Modules) (M : Y.Modules)
    (b : T.left ⟶ C.left) (hb : f.left ≫ p.left = q ≫ π) (hc : f'.left ≫ p.left = b)
    (hw : b = (t.left ≫ q) ≫ π)
    {P : T.left.Modules}
    (s : (Modules.pullback x.left).obj L ⟶ (Modules.pullback q).obj M)
    (v : (Modules.pullback x'.left).obj L ⟶ P)
    (j : P ≅ (Modules.pullback (t.left ≫ q)).obj M)
    (hv : ((Modules.pullbackComp t.left x.left).app L).inv ≫ (Modules.pullback t.left).map s ≫
        ((Modules.pullbackComp t.left q).app M).hom =
      ((Modules.pullbackCongr (congrArg (fun o : T ⟶ X => o.left) hx)).app L).hom ≫
        (v ≫ j.hom)) :
    evaluatedRestriction p f' x' L b hc v ≫
        (((Modules.pushforward b).mapIso j ≪≫ (Modules.pushforwardCongr hw).app _).hom) =
      evaluatedRestriction p f x L (q ≫ π) hb s ≫ descentRight t.left q π M := by
  exact comparisonSquare p t f x hf hx L (q ≫ π) b ((t.left ≫ q) ≫ π) hb
    (Category.assoc t.left q π).symm hc hw s _ v j hv

set_option maxHeartbeats 300000 in
private theorem assembleComparison {S : Scheme.{u}} {F X C B T : Over S}
    (p : F ⟶ C) (l t : T ⟶ B) (d : B ⟶ F) (z : B ⟶ X)
    (f fg : T ⟶ F) (x gx : T ⟶ X)
    (htl : t ≫ d = f) (hll : l ≫ d = fg) (htr : t ≫ z = gx) (hlr : l ≫ z = x)
    {Y : Scheme.{u}} (q : B.left ⟶ Y) (π : Y ⟶ C.left)
    (w : l.left ≫ q = t.left ≫ q) (cart : d.left ≫ p.left = q ≫ π)
    (L : X.left.Modules) (M : Y.Modules)
    (s : (Modules.pullback z.left).obj L ≅ (Modules.pullback q).obj M)
    (A : (Modules.pullback x.left).obj L ≅ (Modules.pullback gx.left).obj L)
    (hb : fg.left ≫ p.left = f.left ≫ p.left)
    (ev : IsIso ((Modules.pullbackPushforwardAdjunction d.left).homEquiv _ _ (evaluate d z L)))
    (compat : (pullIso l.left z.left q s).hom ≫ ((Modules.pullbackCongr w).app M).hom =
      (((Modules.pullbackCongr (congrArg (fun o : T ⟶ X => o.left) hlr)).app L) ≪≫ A ≪≫
        ((Modules.pullbackCongr (congrArg (fun o : T ⟶ X => o.left) htr)).app L).symm).hom ≫
      (pullIso t.left z.left q s).hom) :
    Nonempty (equalizer
        (evaluatedRestriction p fg x L (f.left ≫ p.left) hb (𝟙 _))
        (evaluatedRestriction p f gx L (f.left ≫ p.left) rfl A.inv) ≅
      equalizer (descentLeft w π M) (descentRight t.left q π M)) := by
  let b := f.left ≫ p.left
  let c := (t.left ≫ q) ≫ π
  have hc : b = c := by
    dsimp only [b, c]
    rw [← htl]
    change (t.left ≫ d.left) ≫ p.left = (t.left ≫ q) ≫ π
    rw [Category.assoc, Category.assoc, cart]
  let il := (Modules.pullbackCongr (congrArg (fun o : T ⟶ X => o.left) hlr)).app L
  let it := (Modules.pullbackCongr (congrArg (fun o : T ⟶ X => o.left) htr)).app L
  let Tl := pullIso l.left z.left q s
  let Tt := pullIso t.left z.left q s
  let ω := (Modules.pullbackCongr w).app M
  let i := il.symm ≪≫ Tl ≪≫ ω
  let m := evaluatedRestriction p d z L (q ≫ π) cart s.hom
  have hm : IsIso m := evaluatedRestriction_isIso p d z L (q ≫ π) cart s
  let n := (Modules.pushforward b).mapIso i ≪≫ (Modules.pushforwardCongr hc).app _
  refine ⟨eqIso (asIso m) n ?_ ?_⟩
  · have hi : ((Modules.pullbackComp l.left z.left).app L).inv ≫
          (Modules.pullback l.left).map s.hom ≫
          (((Modules.pullbackComp l.left q).app M).hom ≫ ω.hom) =
        il.hom ≫ (𝟙 _ ≫ i.hom) :=
      (comparisonPull l.left z.left q w s).trans (comparisonLeftAlgebra il Tl ω)
    rw [asIso_hom]
    exact comparisonDescentLeft p l t d z hll hlr q π w L M b cart hb hc s.hom (𝟙 _) i hi
  · have hi : ((Modules.pullbackComp t.left z.left).app L).inv ≫
          (Modules.pullback t.left).map s.hom ≫ ((Modules.pullbackComp t.left q).app M).hom =
        it.hom ≫ (A.inv ≫ i.hom) :=
      comparisonRightAlgebra it A i Tt (compatibilityAlgebra il A it Tl ω Tt compat)
    rw [asIso_hom]
    exact comparisonDescentRight p t d z htl htr q π L M b cart rfl hc s.hom A.inv i hi

set_option maxHeartbeats 300000 in
private theorem assembleComparisonAnchored {S : Scheme.{u}} {F X C B T : Over S}
    (p : F ⟶ C) (l t : T ⟶ B) (d : B ⟶ F) (z : B ⟶ X)
    (f fg : T ⟶ F) (x gx : T ⟶ X)
    (htl : t ≫ d = f) (hll : l ≫ d = fg) (htr : t ≫ z = gx) (hlr : l ≫ z = x)
    {Y : Scheme.{u}} (q : B.left ⟶ Y) (π : Y ⟶ C.left)
    (w : l.left ≫ q = t.left ≫ q) (cart : d.left ≫ p.left = q ≫ π)
    (L : X.left.Modules) (M : Y.Modules)
    (s : (Modules.pullback z.left).obj L ≅ (Modules.pullback q).obj M)
    (A : (Modules.pullback x.left).obj L ≅ (Modules.pullback gx.left).obj L)
    (hb : fg.left ≫ p.left = f.left ≫ p.left)
    (ev : IsIso ((Modules.pullbackPushforwardAdjunction d.left).homEquiv _ _ (evaluate d z L)))
    (I : (Modules.pullback (l.left ≫ z.left)).obj L ≅
      (Modules.pullback (t.left ≫ z.left)).obj L)
    (hI : I =
      ((Modules.pullbackCongr (congrArg (fun o : T ⟶ X => o.left) hlr)).app L) ≪≫ A ≪≫
        ((Modules.pullbackCongr (congrArg (fun o : T ⟶ X => o.left) htr)).app L).symm)
    (compat : (pullIso l.left z.left q s).hom ≫ ((Modules.pullbackCongr w).app M).hom =
      I.hom ≫ (pullIso t.left z.left q s).hom) :
    Nonempty (equalizer
        (evaluatedRestriction p fg x L (f.left ≫ p.left) hb (𝟙 _))
        (evaluatedRestriction p f gx L (f.left ≫ p.left) rfl A.inv) ≅
      equalizer (descentLeft w π M) (descentRight t.left q π M)) := by
  rw [hI] at compat
  exact @assembleComparison S F X C B T p l t d z f fg x gx htl hll htr hlr
    Y q π w cart L M s A hb ev compat

set_option maxHeartbeats 250000 in
private theorem comparisonOrbit {S : Scheme.{u}} {G C F X : Over S} [GrpObj G]
    {p : F ⟶ C} {r : RightAction G F} (hp : IsTorsor p r)
    {a : LeftAction G X} {L : X.left.Modules}
    (ev : IsIso (evalMap (F := F) L))
    {e : LinearizationIso a L} {Y : AssociatedSpace p r a}
    (M : AssociatedLine e Y) (hM : M.IsCompatible) :
    Nonempty (associatedSections p r hp a e ≅
      equalizer (descentLeft Y.orbit Y.π M.sheaf)
        (descentRight (orbitRight F a).left Y.quotient Y.π M.sheaf)) := by
  let q : (F ⊗ G) ⊗ X ⟶ F ⊗ G := fst (F ⊗ G) X
  let x : (F ⊗ G) ⊗ X ⟶ X := snd (F ⊗ G) X
  let f : (F ⊗ G) ⊗ X ⟶ F := q ≫ fst F G
  let fg : (F ⊗ G) ⊗ X ⟶ F := q ≫ r.act
  let g : (F ⊗ G) ⊗ X ⟶ G := q ≫ snd F G
  let gx : (F ⊗ G) ⊗ X ⟶ X := lift g x ≫ a.act
  let A := actOnFiber a e g x
  have htl : orbitRight F a ≫ fst F X = f := lift_fst f gx
  have hll : orbitLeft r X ≫ fst F X = fg := lift_fst fg x
  have htr : orbitRight F a ≫ snd F X = gx := lift_snd f gx
  have hlr : orbitLeft r X ≫ snd F X = x := lift_snd fg x
  have hb : fg.left ≫ p.left = f.left ≫ p.left := by
    change (q.left ≫ r.act.left) ≫ p.left = (q.left ≫ (fst F G).left) ≫ p.left
    simp only [Category.assoc, hp.2.2.2.w]
  change Nonempty (equalizer
      (evaluatedRestriction p fg x L (f.left ≫ p.left) hb (𝟙 _))
      (evaluatedRestriction p f gx L (f.left ≫ p.left) rfl A.inv) ≅ _)
  refine @assembleComparisonAnchored S F X C (F ⊗ X) ((F ⊗ G) ⊗ X) p (orbitLeft r X) (orbitRight F a) (fst F X) (snd F X) f fg x gx
    htl hll htr hlr Y.Y Y.quotient Y.π Y.orbit Y.cartesian.w L M.sheaf M.trivialization
    A hb ev (orbitFiberIso r a e) ?_ ?_
  · rfl
  · unfold AssociatedLine.IsCompatible at hM
    exact hM

end

end

private theorem projectiveComparison {k : Type u} [Field k]
    {G C F X : Over (Spec (.of k))} [GrpObj G]
    (hX : IsProjectiveVariety X) {p : F ⟶ C} {r : RightAction G F}
    (hp : IsTorsor p r) {a : LeftAction G X} {L : X.left.Modules}
    (hL : IsLineBundle L) {e : LinearizationIso a L} {Y : AssociatedSpace p r a}
    (M : AssociatedLine e Y) (hM : M.IsCompatible) :
    Nonempty (associatedSections p r hp a e ≅
      equalizer (descentLeft Y.orbit Y.π M.sheaf)
        (descentRight (orbitRight F a).left Y.quotient Y.π M.sheaf)) :=
  comparisonOrbit hp (evalMap_isIso hX L hL) M hM

end OMA.Mo456865

open OMA.Mo456865

theorem OMA.solution : type_of% @OMA.S_mo_456865.main := by
  intro k _ _ _ G C F X _ _ _ _ _ hX p r hp a L hL e _ Y M hM
  haveI : Flat Y.quotient := MorphismProperty.of_isPullback (P := @Flat) Y.cartesian hp.1
  haveI : Surjective Y.quotient :=
    MorphismProperty.of_isPullback (P := @Surjective) Y.cartesian hp.2.1
  haveI : LocallyOfFinitePresentation Y.quotient :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) Y.cartesian hp.2.2.1
  obtain ⟨i⟩ := descentEqualizer (orbitKernel hp Y) Y.π M.sheaf M.line
  obtain ⟨j⟩ := projectiveComparison hX hp hL M hM
  exact ⟨i ≪≫ j.symm⟩
