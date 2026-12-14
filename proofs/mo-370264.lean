import OMAStatements.S_mo_370264

/-
Crux. For every universe u, take k = ULift.{u} (ZMod 2) and let E be the
Fermat cubic A^3 + B^3 + C^3 = 0 over k. There exist smooth integral projective
k-schemes X and Y, with Y the projective plane and X the closed incidence
locus U B = V A in Y × E, and a surjective projective k-morphism f : X ⟶ Y
given by its projection. With D = D(T) ⊆ Y and p = [1:0:0], there exist
opens L = D(A) ∩ f⁻¹D and R = D(B) ∩ f⁻¹D with L ∪ R = f⁻¹D, a nonzero
a = U/T in Γ(Y, D), and c = (C/A)^2 / (B/A) in Γ(X, L ∩ R) such that
there exist r ∈ Γ(X, L) and s ∈ Γ(X, R) with (f* a)c = r| − s| on L ∩ R,
and for every open W ⊆ D and every proof that p ∈ W, for every
r ∈ Γ(X, L ∩ f⁻¹W) and s ∈ Γ(X, R ∩ f⁻¹W), the difference r| − s|
on L ∩ R ∩ f⁻¹W is different from c restricted to that open.

The remaining Lean assertion is that there exist X Y : Scheme.{u},
x : X ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod 2))),
y : Y ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod 2))), and f : X ⟶ Y with
f ≫ y = x ∧ IsIntegral X ∧ IsIntegral Y ∧ Smooth x ∧ Smooth y ∧
projectiveOver x (𝟙 _) ∧ projectiveOver y (𝟙 _) ∧ Surjective f ∧
projectiveOver f y ∧ 1 < topologicalKrullDim Y ∧
Nonempty (FermatCharts (ULift.{u} (ZMod 2)) f).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace OMA.Test

noncomputable section

abbrev restrictSection {X : Scheme.{u}} (M : X.Modules) {V W : X.Opens}
    (h : V ≤ W) : Γ(M, W) ⟶ Γ(M, V) := M.presheaf.map (homOfLE h).op

private def abelianSheaf (X : Scheme.{u}) :
    X.Modules ⥤ TopCat.Sheaf Ab X :=
  SheafOfModules.toSheaf X.ringCatSheaf

private theorem preservesFiniteColimitsAbelianSheaf (X : Scheme.{u}) :
    PreservesFiniteColimits (abelianSheaf X) := by
  let R := X.ringCatSheaf
  let S := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
  let a := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  let F := SheafOfModules.forget.{u} R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  let e : F ⋙ S ≅ 𝟭 _ :=
    asIso a.counit
  let e₂ : S ⋙ abelianSheaf X ≅ PresheafOfModules.toPresheaf.{u} R.obj ⋙
      presheafToSheaf _ Ab.{u} := PresheafOfModules.sheafificationCompToSheaf _
  letI : PreservesFiniteColimits (S ⋙ abelianSheaf X) := by
    letI : PreservesFiniteColimits (PresheafOfModules.toPresheaf.{u} R.obj) :=
      PresheafOfModules.Finite.toPresheaf_preservesFiniteColimits R.obj
    letI : (presheafToSheaf (Opens.grothendieckTopology X) Ab.{u}).IsLeftAdjoint :=
      (sheafificationAdjunction (Opens.grothendieckTopology X) Ab.{u}).isLeftAdjoint
    let hcomp : PreservesFiniteColimits (PresheafOfModules.toPresheaf.{u} R.obj ⋙
        presheafToSheaf (Opens.grothendieckTopology X) Ab.{u}) :=
      comp_preservesFiniteColimits _ _
    exact @preservesFiniteColimits_of_natIso _ _ _ _ _ _ e₂.symm hcomp
  constructor
  intro J _ _
  constructor
  intro K
  constructor
  intro c hc
  let d := colimit.cocone (K ⋙ F)
  let hd := colimit.isColimit (K ⋙ F)
  let hc' : IsColimit ((F ⋙ S).mapCocone c) :=
    IsColimit.mapCoconeEquiv e.symm hc
  let ed : S.mapCocone d ≅ (F ⋙ S).mapCocone c :=
    (isColimitOfPreserves S hd).uniqueUpToIso hc'
  let hc'' : IsColimit (((F ⋙ S) ⋙ abelianSheaf X).mapCocone c) :=
    (isColimitOfPreserves (S ⋙ abelianSheaf X) hd).ofIsoColimit
      ((Cocones.functoriality _ (abelianSheaf X)).mapIso ed)
  exact ⟨IsColimit.mapCoconeEquiv
    (Functor.isoWhiskerRight e (abelianSheaf X) ≪≫ Functor.leftUnitor _)
    hc''⟩

set_option maxHeartbeats 400000 in
private theorem injectiveRestriction {X : Scheme.{u}} (M : X.Modules) [Injective M]
    {V W : X.Opens} (h : V ≤ W) : Function.Surjective (restrictSection M h) := by
  let R := X.ringCatSheaf
  let S := PresheafOfModules.sheafification (𝟙 R.obj)
  let F := yoneda ⋙ PresheafOfModules.free R.obj
  let g : F.obj V ⟶ F.obj W := F.map (homOfLE h)
  haveI : Mono g := by
    apply (PresheafOfModules.toPresheaf R.obj).mono_of_mono_map
    rw [NatTrans.mono_iff_mono_app]
    intro U
    apply (AddCommGrpCat.mono_iff_injective _).mpr
    have hinj : Function.Injective ((yoneda.map (homOfLE h)).app U) := by
      change Function.Injective (fun f : U.unop ⟶ V => f ≫ homOfLE h)
      exact fun _ _ _ => Subsingleton.elim _ _
    exact Finsupp.mapDomain_injective hinj
  haveI : Mono (S.map g) := inferInstance
  intro s
  let e := PresheafOfModules.sheafificationHomEquiv (𝟙 R.obj) (P := F.obj V) (F := M)
  let j : S.obj (F.obj V) ⟶ M := e.symm (PresheafOfModules.freeYonedaEquiv.symm s)
  letI : Injective (C := SheafOfModules R) M := ‹Injective (C := X.Modules) M›
  let l : S.obj (F.obj W) ⟶ M := Injective.factorThru j (S.map g)
  have hl : S.map g ≫ l = j := Injective.comp_factorThru j (S.map g)
  let a := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  let l' : F.obj W ⟶ M.val := a.homEquiv (F.obj W) M l
  have hl' : g ≫ l' = PresheafOfModules.freeYonedaEquiv.symm s := by
    have hn := (a.homEquiv_naturality_left g l).symm
    rw [show S.map g ≫ l = j from hl] at hn
    exact hn.trans (e.apply_symm_apply _)
  let v : (F.obj V).obj (op V) := ModuleCat.freeMk (𝟙 V)
  let w : (F.obj W).obj (op W) := ModuleCat.freeMk (𝟙 W)
  refine ⟨l'.app (op W) w, ?_⟩
  change M.val.map (homOfLE h).op (l'.app (op W) w) = s
  rw [← PresheafOfModules.naturality_apply]
  have hv : (F.obj W).map (homOfLE h).op w = g.app (op V) v := by
    let T := (ModuleCat.restrictScalars (R.obj.map (homOfLE h).op).hom).obj
      ((F.obj W).obj (op V))
    let φ : (W ⟶ W) ⟶ T := ↾fun t ↦ ModuleCat.freeMk (homOfLE h ≫ t)
    let ψ := (yoneda.map (homOfLE h)).app (op V)
    exact (ModuleCat.freeDesc_apply φ (𝟙 W)).trans
      ((congrArg ModuleCat.freeMk (Subsingleton.elim (homOfLE h ≫ 𝟙 W) (ψ (𝟙 V)))).trans
        (ModuleCat.free_map_apply ψ (𝟙 V)).symm)
  rw [hv]
  change (g ≫ l').app (op V) v = s
  rw [hl']
  exact PresheafOfModules.freeYonedaEquiv_symm_app _ _ _

private theorem exactSections {X : Scheme.{u}} (S : ShortComplex X.Modules)
    (hex : S.Exact) (hm : Mono S.f) {U : X.Opens} (s : Γ(S.X₂, U))
    (hs : S.g.app U s = 0) : ∃ t : Γ(S.X₁, U), S.f.app U t = s := by
  let F := abelianSheaf X
  letI : F.Additive := inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Additive
  have h := ((Functor.preservesFiniteLimits_tfae F).out 3 1 rfl rfl).mp
    (by exact inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf X.ringCatSheaf)))
    S ⟨hex, hm⟩
  exact TopCat.Sheaf.sections_exact_of_left_exact h.1 h.2 s hs

private theorem epiSectionsLocally {X : Scheme.{u}} {M N : X.Modules} (g : M ⟶ N)
    [Epi g] {U : X.Opens} (s : Γ(N, U)) (p : X) (hp : p ∈ U) :
    ∃ (W : X.Opens) (hWU : W ≤ U), p ∈ W ∧
      ∃ t : Γ(M, W), g.app W t = restrictSection N hWU s := by
  let F := abelianSheaf X
  letI : PreservesFiniteColimits F := preservesFiniteColimitsAbelianSheaf X
  haveI : Epi (F.map g) := Functor.map_epi F g
  have h := (TopCat.Sheaf.isLocallySurjective_iff_epi (F.map g)).mpr inferInstance
  obtain ⟨W, hWU, ht, hpW⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp h U s p hp
  exact ⟨W, hWU, hpW, ht⟩

@[simp] private theorem res_res {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens}
    (h₁ : U ≤ V) (h₂ : V ≤ W) (s : Γ(M, W)) :
    restrictSection M h₁ (restrictSection M h₂ s) =
      restrictSection M (h₁.trans h₂) s := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

@[simp] private theorem res_app {X : Scheme.{u}} {M N : X.Modules} (g : M ⟶ N)
    {U V : X.Opens} (h : U ≤ V) (s : Γ(M, V)) :
    restrictSection N h (g.app V s) = g.app U (restrictSection M h s) :=
  (NatTrans.naturality_apply g.mapPresheaf (homOfLE h).op s).symm

private theorem glueTwo {X : Scheme.{u}} (M : X.Modules) {A B U : X.Opens}
    (hA : A ≤ U) (hB : B ≤ U) (hcover : A ⊔ B = U) (s : Γ(M, A)) (t : Γ(M, B))
    (hst : restrictSection M inf_le_left s = restrictSection M inf_le_right t) :
    ∃! z : Γ(M, U), restrictSection M hA z = s ∧ restrictSection M hB z = t := by
  let F := (abelianSheaf X).obj M
  let V : Fin 2 → X.Opens := ![A, B]
  let v : (i : Fin 2) → Γ(M, V i)
    | 0 => s
    | 1 => t
  let incl : ∀ i, V i ⟶ U
    | 0 => homOfLE hA
    | 1 => homOfLE hB
  have hU : U ≤ ⨆ i, V i := by
    rw [← hcover]
    exact sup_le (le_iSup V 0) (le_iSup V 1)
  have hV : TopCat.Presheaf.IsCompatible F.obj V v := by
    simp only [TopCat.Presheaf.IsCompatible, Fin.forall_fin_two]
    refine ⟨⟨rfl, hst⟩, Eq.symm ?_, rfl⟩
    change restrictSection M (show B ⊓ A ≤ A from inf_le_right) s =
      restrictSection M (show B ⊓ A ≤ B from inf_le_left) t
    apply_fun restrictSection M (show B ⊓ A ≤ A ⊓ B by rw [inf_comm]) at hst
    simpa only [res_res] using hst
  have hg := F.existsUnique_gluing' V U incl hU v hV
  simp only [Fin.forall_fin_two] at hg
  exact hg

open OMA.S_mo_370264

private structure CechTorsion {X Y : Scheme.{u}} (f : X ⟶ Y) where
  U : Y.Opens
  p : Y
  mem_U : p ∈ U
  A : X.Opens
  B : X.Opens
  cover : A ⊔ B = f ⁻¹ᵁ U
  a : Γ(Y, U)
  a_ne_zero : a ≠ 0
  c : Γ(structureModule X, A ⊓ B)
  killed :
    ∃ (r : Γ(structureModule X, A)) (s : Γ(structureModule X, B)),
      X.presheaf.map (homOfLE (show A ⊓ B ≤ f ⁻¹ᵁ U from
        inf_le_left.trans (le_sup_left.trans cover.le))).op (f.app U a) • c =
        restrictSection (structureModule X) inf_le_left r -
        restrictSection (structureModule X) inf_le_right s
  survives :
    ∀ (W : Y.Opens) (hWU : W ≤ U), p ∈ W →
      ∀ (r : Γ(structureModule X, A ⊓ f ⁻¹ᵁ W))
        (s : Γ(structureModule X, B ⊓ f ⁻¹ᵁ W)),
        restrictSection (structureModule X) (show (A ⊓ B) ⊓ f ⁻¹ᵁ W ≤ A ⊓ f ⁻¹ᵁ W from
            inf_le_inf_right _ inf_le_left) r -
          restrictSection (structureModule X) (show (A ⊓ B) ⊓ f ⁻¹ᵁ W ≤ B ⊓ f ⁻¹ᵁ W from
            inf_le_inf_right _ inf_le_right) s ≠
          restrictSection (structureModule X) inf_le_left c

private theorem app_comp_apply {X : Scheme.{u}} {M N P : X.Modules}
    (g : M ⟶ N) (h : N ⟶ P) (U : X.Opens) (s : Γ(M, U)) :
    (g ≫ h).app U s = h.app U (g.app U s) := rfl

private theorem app_zero_of_comp_zero {X : Scheme.{u}} {M N P : X.Modules}
    {g : M ⟶ N} {h : N ⟶ P} (hh : g ≫ h = 0) (U : X.Opens) (s : Γ(M, U)) :
    h.app U (g.app U s) = 0 := by
  rw [← app_comp_apply, hh, Scheme.Modules.Hom.zero_app]
  rfl

private theorem app_injective {X : Scheme.{u}} {M N : X.Modules} (g : M ⟶ N)
    [Mono g] (U : X.Opens) : Function.Injective (g.app U) := by
  haveI : Mono g.mapPresheaf := Functor.map_mono (Scheme.Modules.toPresheaf X) g
  haveI : Mono (g.app U) := (NatTrans.mono_iff_mono_app _).mp
    (show Mono g.mapPresheaf from inferInstance) (op U)
  exact (AddCommGrpCat.mono_iff_injective _).mp inferInstance

private theorem localSectionPreimage {X : Scheme.{u}} (S : ShortComplex X.Modules)
    (hex : S.Exact) {U : X.Opens} (s : Γ(S.X₂, U)) (hs : S.g.app U s = 0)
    (p : X) (hp : p ∈ U) : ∃ (W : X.Opens) (hWU : W ≤ U), p ∈ W ∧
      ∃ t : Γ(S.X₁, W), S.f.app W t = restrictSection S.X₂ hWU s := by
  let T := ShortComplex.mk (image.ι S.f) S.g (image_ι_comp_eq_zero S.zero)
  obtain ⟨b, hb⟩ := exactSections T (ShortComplex.exact_of_f_is_kernel T hex.isLimitImage')
    inferInstance s hs
  obtain ⟨W, hWU, hpW, t, ht⟩ := epiSectionsLocally (factorThruImage S.f) b p hp
  refine ⟨W, hWU, hpW, t, ?_⟩
  have hb' : (image.ι S.f).app U b = s := hb
  rw [← image.fac S.f, app_comp_apply, ht, ← res_app, hb']

private theorem eq_of_res_eq {X : Scheme.{u}} (M : X.Modules) {A B U : X.Opens}
    (hA : A ≤ U) (hB : B ≤ U) (hcover : A ⊔ B = U) (s t : Γ(M, U))
    (ha : restrictSection M hA s = restrictSection M hA t)
    (hb : restrictSection M hB s = restrictSection M hB t) : s = t := by
  obtain ⟨z, _, hz⟩ := glueTwo M hA hB hcover (restrictSection M hA t)
    (restrictSection M hB t) (by rw [res_res, res_res])
  exact (hz s ⟨ha, hb⟩).trans (hz t ⟨rfl, rfl⟩).symm

set_option maxHeartbeats 1200000 in
private theorem not_torsionFree_of_cech {X Y : Scheme.{u}} {f : X ⟶ Y}
    (D : CechTorsion f) (I : InjectiveResolution (structureModule X)) :
    ¬ torsionFree (higherDirectImage f I 1) := by
  let O := structureModule X
  let N := I.cocomplex.X 0
  let P := I.cocomplex.X 1
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 O
  let j : O ⟶ N := e.inv ≫ I.ι.f 0
  let d : N ⟶ P := I.cocomplex.d 0 1
  let d' := I.cocomplex.d 1 2
  have hjd : j ≫ d = 0 := by
    change (e.inv ≫ I.ι.f 0) ≫ I.cocomplex.d 0 1 = 0
    rw [Category.assoc]
    erw [I.ι_f_zero_comp_complex_d]
    rfl
  let S₀ := ShortComplex.mk j d hjd
  have hj : IsLimit (KernelFork.ofι j hjd) :=
    IsLimit.ofIsoLimit I.isLimitKernelFork (Fork.ext e (by
      change e.hom ≫ e.inv ≫ I.ι.f 0 = I.ι.f 0
      exact e.hom_inv_id_assoc _))
  have hS₀ : S₀.Exact := ShortComplex.exact_of_f_is_kernel S₀ hj
  letI : Mono j := mono_of_isLimit_fork hj
  let A := D.A
  let B := D.B
  let U := D.U
  let V := f ⁻¹ᵁ U
  have hA : A ≤ V := le_sup_left.trans D.cover.le
  have hB : B ≤ V := le_sup_right.trans D.cover.le
  letI : Injective N := I.injective 0
  obtain ⟨n, hn⟩ := injectiveRestriction N (show A ⊓ B ≤ A from inf_le_left)
    (j.app (A ⊓ B) D.c)
  obtain ⟨z, ⟨hzA, hzB⟩, _⟩ := glueTwo P hA hB D.cover (d.app A n) 0 (by
    rw [res_app, hn, app_zero_of_comp_zero hjd, map_zero])
  have hz : d'.app V z = 0 := by
    apply eq_of_res_eq _ hA hB D.cover
    · rw [res_app, hzA, map_zero, app_zero_of_comp_zero (I.complex_d_comp 0)]
    · rw [res_app, hzB, map_zero, map_zero]
  let K := ((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let m := K.iCycles 1
  let v := K.toCycles 0 1
  let q := K.homologyπ 1
  let T := ShortComplex.mk m (K.d 1 2) (K.iCycles_d 1 2)
  have hT : T.Exact := ShortComplex.exact_of_f_is_kernel T
    (K.cyclesIsKernel 1 2 ((ComplexShape.up ℕ).next_eq' rfl))
  obtain ⟨z', hz'⟩ := exactSections T hT inferInstance z hz
  have hm (W : Y.Opens) (s : Γ(K.X 0, W)) : m.app W (v.app W s) = d.app (f ⁻¹ᵁ W) s := by
    rw [← app_comp_apply, K.toCycles_i]
    rfl
  have hkilled : D.a • q.app U z' = 0 := by
    obtain ⟨r, s, hrs⟩ := D.killed
    let aV := f.app U D.a
    let aA := X.presheaf.map (homOfLE hA).op aV
    let wA := aA • n - j.app A r
    let wB := -j.app B s
    have hwAB : restrictSection N inf_le_left wA = restrictSection N inf_le_right wB := by
      simp only [wA, wB, map_sub, map_neg, res_app]
      rw [show restrictSection N inf_le_left (aA • n) =
          X.presheaf.map (homOfLE (inf_le_left.trans hA)).op aV • j.app (A ⊓ B) D.c by
        rw [Scheme.Modules.map_smul, hn]
        dsimp [aA]
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl]
      rw [← Scheme.Modules.Hom.app_smul, hrs, map_sub]
      abel
    obtain ⟨w, ⟨hwA, hwB⟩, _⟩ := glueTwo N hA hB D.cover wA wB hwAB
    have hdw : d.app V w = aV • z := by
      apply eq_of_res_eq _ hA hB D.cover
      · simp only [res_app, hwA, wA, map_sub, Scheme.Modules.Hom.app_smul,
          app_zero_of_comp_zero hjd, sub_zero]
        rw [Scheme.Modules.map_smul, hzA]
      · simp only [res_app, hwB, wB, map_neg, app_zero_of_comp_zero hjd, neg_zero]
        rw [Scheme.Modules.map_smul, hzB, smul_zero]
    have hcycle : v.app U w = D.a • z' := by
      apply app_injective m U
      erw [hm U w, Scheme.Modules.Hom.app_smul, show m.app U z' = z from hz']
      exact hdw
    rw [← Scheme.Modules.Hom.app_smul, ← hcycle]
    exact app_zero_of_comp_zero (K.toCycles_comp_homologyπ 0 1) U w
  intro ht
  have hs : q.app U z' = 0 := ht U D.a (q.app U z') D.a_ne_zero hkilled
  let S₁ := ShortComplex.mk v q (K.toCycles_comp_homologyπ 0 1)
  have hS₁ : S₁.Exact := ShortComplex.exact_of_g_is_cokernel S₁
    (K.homologyIsCokernel 0 1 ((ComplexShape.up ℕ).prev_eq' rfl))
  obtain ⟨W, hWU, hpW, b, hb⟩ := localSectionPreimage S₁ hS₁ z' hs D.p D.mem_U
  have hb' : d.app (f ⁻¹ᵁ W) b = restrictSection P (show f ⁻¹ᵁ W ≤ V from
      (TopologicalSpace.Opens.map f.base).monotone hWU) z := by
    change v.app W b = _ at hb
    rw [← hm W b, hb, ← res_app, show m.app U z' = z from hz']
    rfl
  let F := f ⁻¹ᵁ W
  have hFV : F ≤ V := (TopologicalSpace.Opens.map f.base).monotone hWU
  let AF := A ⊓ F
  let BF := B ⊓ F
  let a₀ := restrictSection N (show AF ≤ A from inf_le_left) n
  let bA := restrictSection N (show AF ≤ F from inf_le_right) b
  let bB := restrictSection N (show BF ≤ F from inf_le_right) b
  have hda : d.app AF (a₀ - bA) = 0 := by
    have ha := res_app d (show AF ≤ A from inf_le_left) n
    have hbA := res_app d (show AF ≤ F from inf_le_right) b
    erw [map_sub, ← ha, ← hbA, hb', ← hzA, res_res, res_res, sub_self]
  have hdb : d.app BF (-bB) = 0 := by
    have hbB := res_app d (show BF ≤ F from inf_le_right) b
    erw [map_neg, ← hbB, hb', res_res, ← res_res P (show BF ≤ B from inf_le_left) hB,
      hzB, map_zero, neg_zero]
  obtain ⟨r, hr⟩ := exactSections S₀ hS₀ inferInstance _ hda
  obtain ⟨s, hs⟩ := exactSections S₀ hS₀ inferInstance _ hdb
  apply D.survives W hWU hpW r s
  let C := (A ⊓ B) ⊓ F
  apply app_injective j C
  change j.app AF r = a₀ - bA at hr
  change j.app BF s = -bB at hs
  have hCA : C ≤ AF := inf_le_inf_right _ inf_le_left
  have hCB : C ≤ BF := inf_le_inf_right _ inf_le_right
  have hCAB : C ≤ A ⊓ B := inf_le_left
  change j.app C (restrictSection O hCA r - restrictSection O hCB s) =
    j.app C (restrictSection O hCAB D.c)
  rw [map_sub, ← res_app j hCA r, ← res_app j hCB s, hr, hs]
  simp only [map_sub, map_neg, a₀, bA, bB, res_res]
  have hEq : restrictSection N hCB (restrictSection N (show BF ≤ F from inf_le_right) b) =
      restrictSection N hCA (restrictSection N (show AF ≤ F from inf_le_right) b) :=
    (res_res N hCB inf_le_right b).trans (res_res N hCA inf_le_right b).symm
  erw [sub_neg_eq_add, hEq, sub_add_cancel,
    ← res_res N (show C ≤ A ⊓ B from inf_le_left) inf_le_left,
    hn, res_app]

end
end OMA.Test

open Polynomial Module

namespace OMA.CubicTest

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] [Nontrivial R] [Nontrivial S]

abbrev cubic (a : R) : R[X] := X ^ 3 + C a

private theorem cubic_monic (a : R) : (cubic a).Monic :=
  monic_X_pow_add_C a (by decide)

abbrev CubicRoot (a : R) := AdjoinRoot (cubic a)

abbrev root (a : R) : CubicRoot a := AdjoinRoot.root _

abbrev inc (a : R) : R →+* CubicRoot a := AdjoinRoot.of _

private theorem root_cube (a : R) : root a ^ 3 = -inc a a := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [cubic, eval₂_add, eval₂_pow, eval₂_X, eval₂_C] using
    (AdjoinRoot.eval₂_root (cubic a))

def coord (a : R) (j : Fin 3) : CubicRoot a →ₗ[R] R :=
  (lcoeff R j).comp (AdjoinRoot.modByMonicHom (cubic_monic a))

private theorem coord_term (a r : R) (i j : Fin 3) :
    coord a j (inc a r * root a ^ (i : ℕ)) = if i = j then r else 0 := by
  rw [show inc a r * root a ^ (i : ℕ) = AdjoinRoot.mk (cubic a) (monomial i r) by
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]]
  change ((AdjoinRoot.modByMonicHom (cubic_monic a))
    (AdjoinRoot.mk (cubic a) (monomial i r))).coeff j = _
  rw [AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff (cubic_monic a)).mpr, coeff_monomial]
  · simp only [Fin.ext_iff]
  · apply lt_of_le_of_lt (degree_monomial_le _ _)
    rw [degree_eq_natDegree (cubic_monic a).ne_zero, cubic, natDegree_X_pow_add_C]
    exact_mod_cast i.isLt

private theorem cubic_expansion (a : R) (z : CubicRoot a) :
    (∑ i : Fin 3, inc a (coord a i z) * root a ^ (i : ℕ)) = z := by
  let B : PowerBasis R (CubicRoot a) := AdjoinRoot.powerBasis' (cubic_monic a)
  let e : Fin (cubic a).natDegree ≃ Fin 3 :=
    finCongr natDegree_X_pow_add_C
  have h := (B.basis.reindex e).sum_repr z
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  erw [Basis.repr_reindex_apply, Basis.reindex_apply, B.basis_eq_pow]
  change _ = ((AdjoinRoot.powerBasisAux' (cubic_monic a)).repr z) (e.symm i) •
    root a ^ (e.symm i : ℕ)
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  have hi : (e.symm i : ℕ) = i.val := by
    simp [e, finCongr]
  rw [hi, Algebra.smul_def]
  rfl

private theorem coord_map {a : R} {b : S} (f : R →+* S) (g : CubicRoot a →+* CubicRoot b)
    (hinc : g.comp (inc a) = (inc b).comp f) (c : S)
    (hroot : g (root a) = inc b c * root b) (z : CubicRoot a) (j : Fin 3) :
    coord b j (g z) = f (coord a j z) * c ^ (j : ℕ) := by
  conv_lhs => rw [← cubic_expansion a z]
  simp only [map_sum, map_mul, map_pow, hroot, mul_pow]
  have hg (r : R) : g (inc a r) = inc b (f r) :=
    RingHom.congr_fun hinc r
  simp only [hg, ← mul_assoc, ← map_pow (inc b), ← map_mul (inc b), coord_term, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

variable (k : Type*) [Field k]

abbrev L := LaurentPolynomial k

abbrev A := CubicRoot (1 + (X : k[X]) ^ 3)

abbrev B := CubicRoot (1 + (LaurentPolynomial.T 1 : L k) ^ 3)

private def reversed : k[X] →+* L k :=
  (LaurentPolynomial.invert (R := k)).toRingHom.comp Polynomial.toLaurent

private def firstChart : A k →+* B k :=
  AdjoinRoot.lift ((inc _).comp Polynomial.toLaurent) (root _) (by
    simp only [cubic, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, eval₂_one, root_cube,
      RingHom.comp_apply, map_add, map_one, map_pow, toLaurent_X, neg_add_cancel])

private theorem reversed_X : reversed k X = LaurentPolynomial.T (-1) := by
  change LaurentPolynomial.invert (Polynomial.toLaurent (X : k[X])) = _
  rw [toLaurent_X, LaurentPolynomial.invert_T]

private def secondChart : A k →+* B k :=
  AdjoinRoot.lift ((inc _).comp (reversed k)) (inc _ (LaurentPolynomial.T (-1)) * root _) (by
    let t : L k := LaurentPolynomial.T (-1)
    let u : L k := LaurentPolynomial.T 1
    let b : L k := 1 + u ^ 3
    have htu : t * u = 1 := by
      rw [show t * u = LaurentPolynomial.T (-1 + 1) from
        (LaurentPolynomial.T_add _ _).symm]
      simp
    have hc : t ^ 3 * -(1 + u ^ 3) + (1 + t ^ 3) = 0 := by
      rw [mul_neg, mul_add, mul_one, ← mul_pow, htu, one_pow]
      ring
    simpa only [cubic, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, eval₂_one, mul_pow, root_cube,
      RingHom.comp_apply, map_add, map_one, map_zero, map_pow, map_mul, map_neg, reversed_X, t, u, b]
      using congrArg (inc b) hc)

private def residue : B k →+ k where
  toFun z := (coord _ 2 z).coeff (-1)
  map_zero' := by simp
  map_add' x y := by simp

private theorem firstChart_residue (z : A k) : residue k (firstChart k z) = 0 := by
  change (coord _ 2 (firstChart k z)).coeff (-1) = 0
  rw [coord_map Polynomial.toLaurent (firstChart k)
    (AdjoinRoot.lift_comp_of _) 1 (by rw [map_one, one_mul]; exact AdjoinRoot.lift_root _)]
  rw [one_pow, mul_one, LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_notin_range]
  rintro ⟨n, hn⟩
  change (↑n : ℤ) = -1 at hn
  omega

private theorem secondChart_residue (z : A k) : residue k (secondChart k z) = 0 := by
  change (coord _ 2 (secondChart k z)).coeff (-1) = 0
  rw [coord_map (reversed k) (secondChart k)
    (AdjoinRoot.lift_comp_of _) (LaurentPolynomial.T (-1))
    (AdjoinRoot.lift_root _)]
  change ((reversed k (coord _ 2 z) * LaurentPolynomial.T (-1) ^ 2).coeff (-1)) = 0
  rw [LaurentPolynomial.T_pow]
  change ((reversed k (coord _ 2 z) * LaurentPolynomial.T (-2)).coeff (-1)) = 0
  generalize coord _ 2 z = p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_mul, AddMonoidAlgebra.coeff_add]
    change _ + _ = (0 : k)
    rw [hp, hq, add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, reversed_X, mul_assoc,
      LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    change ((_ * LaurentPolynomial.T (↑n * -1 + 2 * -1)).coeff (-1) : k) = 0
    rw [show reversed k (C a) = LaurentPolynomial.C a by
      change LaurentPolynomial.invert (Polynomial.toLaurent (C a)) = _
      rw [Polynomial.toLaurent_C, LaurentPolynomial.invert_C]]
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne]
    omega

def cocycle : B k :=
  inc _ (LaurentPolynomial.T (-1)) * root _ ^ 2

private theorem cocycle_residue : residue k (cocycle k) = 1 := by
  let b : L k := 1 + LaurentPolynomial.T 1 ^ 3
  change (coord b 2 (inc b (LaurentPolynomial.T (-1)) * root b ^ (2 : Fin 3).val)).coeff
    (-1) = 1
  rw [coord_term, if_pos rfl]
  change (AddMonoidAlgebra.single (-1) (1 : k)).coeff (-1) = 1
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

theorem cocycle_not_boundary (s t : A k) :
    firstChart k s - secondChart k t ≠ cocycle k := by
  intro h
  have h' := congrArg (residue k) h
  simp [firstChart_residue, secondChart_residue, cocycle_residue] at h'

abbrev fiberRatio : B k := inc _ (LaurentPolynomial.T 1)

def affineLeft : (A k)[X] →+* (B k)[X] := Polynomial.mapRingHom (firstChart k)

def affineRight : (A k)[X] →+* (B k)[X] :=
  Polynomial.eval₂RingHom (C.comp (secondChart k)) (C (fiberRatio k) * X)

def rightPrimitive : (A k)[X] := C (root _) ^ 2 * X

theorem affineCocycle_killed : (X : (B k)[X]) * C (cocycle k) =
    affineLeft k 0 - affineRight k (-rightPrimitive k) := by
  have hunit : fiberRatio k * inc _ (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]
    norm_num
  have hroot : secondChart k (root _) = inc _ (LaurentPolynomial.T (-1)) * root _ :=
    AdjoinRoot.lift_root _
  simp only [map_zero, map_neg, zero_sub, neg_neg, affineRight, rightPrimitive,
    map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C, RingHom.comp_apply, hroot]
  rw [← Polynomial.C_mul, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, mul_comm X]
  apply congrArg (fun z : B k ↦ C z * X)
  unfold cocycle
  rw [mul_pow]
  symm
  calc
    _ = inc _ (LaurentPolynomial.T (-1)) * root _ ^ 2 *
        (fiberRatio k * inc _ (LaurentPolynomial.T (-1))) := by ring
    _ = _ := by rw [hunit, mul_one]

section LocalGeometry

variable [CharP k 2]

private theorem cubicParameter_factor :
    (1 + (X : k[X]) ^ 3) = (X - C 1) * (X ^ 2 + X + 1) := by
  have h : (1 : k[X]) + 1 = 0 := by
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using CharP.cast_eq_zero k[X] 2
  rw [map_one]
  calc
    _ = (-1 : k[X]) + X ^ 3 := by rw [show (-1 : k[X]) = 1 from (eq_neg_of_add_eq_zero_left h).symm]
    _ = _ := by ring

private theorem cubicParameter_not_dvd :
    ¬ ((X : k[X]) - C 1) ^ 2 ∣ 1 + X ^ 3 := by
  rw [cubicParameter_factor, pow_two, mul_dvd_mul_iff_left (X_sub_C_ne_zero 1), dvd_iff_isRoot]
  simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one, one_pow]
  rw [show (1 : k) + 1 = 0 by
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using CharP.cast_eq_zero k 2, zero_add]
  exact one_ne_zero

private theorem fermatCubic_irreducible : Irreducible (cubic (1 + (X : k[X]) ^ 3)) := by
  let d : k[X] := X - C 1
  let P : Ideal k[X] := Ideal.span {d}
  have hp : P.IsPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero 1)).2 (prime_X_sub_C 1)
  apply irreducible_of_eisenstein_criterion (P := P) hp
  · rw [(cubic_monic _).leadingCoeff]
    exact fun h ↦ hp.ne_top (Ideal.eq_top_of_isUnit_mem P h isUnit_one)
  · intro n hn
    rw [cubic, degree_X_pow_add_C (by decide : 0 < (3 : ℕ))] at hn
    have hn' : n < 3 := (Nat.cast_lt (α := WithBot ℕ)).mp hn
    rw [cubic, coeff_add, coeff_X_pow, if_neg (by omega)]
    by_cases h : n = 0
    · subst n
      rw [coeff_C_zero, zero_add, Ideal.mem_span_singleton, cubicParameter_factor]
      exact dvd_mul_right _ _
    · rw [coeff_C, if_neg h, add_zero]
      exact P.zero_mem
  · rw [cubic, degree_X_pow_add_C (by decide : 0 < (3 : ℕ))]
    decide
  · rw [cubic, coeff_add, coeff_X_pow, coeff_C_zero, if_neg (by decide : (0 : ℕ) ≠ 3), zero_add]
    simpa only [P, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
      cubicParameter_not_dvd k
  · exact (cubic_monic _).isPrimitive

private theorem fermatChart_domain : IsDomain (A k) := by
  let q := cubic (1 + (X : k[X]) ^ 3)
  have hq : Irreducible q := fermatCubic_irreducible k
  letI : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq.prime
  change IsDomain (k[X][X] ⧸ Ideal.span {q})
  infer_instance

private abbrev parameter : A k := inc _ X

private theorem fermatEquation : (1 : A k) + parameter k ^ 3 + root _ ^ 3 = 0 := by
  have h := root_cube (1 + (X : k[X]) ^ 3)
  rw [map_add, map_one, map_pow] at h
  rw [h, add_neg_cancel]

private def fermatMap {D : Type*} [CommRing D] [Algebra k D] (r s : D)
    (h : 1 + r ^ 3 + s ^ 3 = 0) : A k →ₐ[k] D :=
  AdjoinRoot.liftAlgHom _ (Polynomial.aeval r) s (by
    simpa only [cubic, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, eval₂_one, AlgHom.coe_toRingHom,
      map_add, map_pow, map_one, aeval_X, add_comm (s ^ 3)] using h)

@[simp] private theorem fermatMap_parameter {D : Type*} [CommRing D] [Algebra k D] (r s : D)
    (h : 1 + r ^ 3 + s ^ 3 = 0) : fermatMap k r s h (parameter k) = r := by
  rw [fermatMap, AdjoinRoot.liftAlgHom_of, aeval_X]

@[simp] private theorem fermatMap_root {D : Type*} [CommRing D] [Algebra k D] (r s : D)
    (h : 1 + r ^ 3 + s ^ 3 = 0) : fermatMap k r s h (root _) = s :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem fermatAlgHom_ext {D : Type*} [CommRing D] [Algebra k D] {g h : A k →ₐ[k] D}
    (ht : g (parameter k) = h (parameter k)) (hz : g (root _) = h (root _)) : g = h := by
  apply DFunLike.coe_injective (F := A k →ₐ[k] D)
  change (g.toRingHom : A k → D) = h.toRingHom
  congr 1
  apply AdjoinRoot.ringHom_ext
  · have he : g.comp (AdjoinRoot.ofAlgHom (S := k) _) =
        h.comp (AdjoinRoot.ofAlgHom (S := k) _) := Polynomial.algHom_ext ht
    exact congrArg AlgHom.toRingHom he
  · exact hz

private theorem fermatLift {D : Type*} [CommRing D] [Algebra k D]
    (I : Ideal D) (hI : I ^ 2 = ⊥) (g : A k →ₐ[k] D ⧸ I) :
    ∃ l : A k →ₐ[k] D, (Ideal.Quotient.mkₐ k I).comp l = g := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (g (parameter k))
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (g (root _))
  let e : D := 1 + r ^ 3 + s ^ 3
  have he : e ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp only [e, map_add, map_one, map_pow, hr, hs]
    calc
      _ = g (1 + (parameter k) ^ 3 + (root _) ^ 3) := by simp
      _ = 0 := by rw [fermatEquation, map_zero]
  have he2 : e ^ 2 = 0 := by
    have hh := Ideal.mul_mem_mul he he
    rw [← pow_two, hI, Ideal.mem_bot] at hh
    simpa only [pow_two] using hh
  have hq : Ideal.Quotient.mk I e = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
  have htwo : (2 : D) = 0 := by
    rw [← map_ofNat (algebraMap k D) 2, show (2 : k) = 0 by
      simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero k 2, map_zero]
  have hone : (1 + e) ^ 3 = 1 + e := by
    calc
      _ = 1 + e + 2 * e + (3 + e) * e ^ 2 := by ring
      _ = _ := by rw [htwo, he2, zero_mul, mul_zero, add_zero, add_zero]
  have hrel : 1 + (r * (1 + e)) ^ 3 + (s * (1 + e)) ^ 3 = 0 := by
    rw [mul_pow, mul_pow, hone]
    calc
      _ = e ^ 2 := by dsimp [e]; ring
      _ = 0 := he2
  refine ⟨fermatMap k _ _ hrel, ?_⟩
  apply fermatAlgHom_ext
  · change Ideal.Quotient.mk I (fermatMap k _ _ hrel (parameter k)) = _
    rw [fermatMap_parameter, map_mul, map_add, map_one, hq, add_zero, mul_one, hr]
  · change Ideal.Quotient.mk I (fermatMap k _ _ hrel (root _)) = _
    rw [fermatMap_root, map_mul, map_add, map_one, hq, add_zero, mul_one, hs]

private theorem fermatChart_smooth : Algebra.Smooth k (A k) := by
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_, ?_⟩
  · intro D _ _ I hI g
    exact fermatLift k I hI g
  · change Algebra.FinitePresentation k
      (k[X][X] ⧸ Ideal.span {cubic (1 + (X : k[X]) ^ 3)})
    exact Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)

private theorem fermatPolynomial_smooth : Algebra.Smooth k (A k)[X] := by
  letI : Algebra.Smooth k (A k) := fermatChart_smooth k
  letI : Algebra.Smooth (A k) (A k)[X] := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.comp k (A k) _

end LocalGeometry

section OverlapGeometry

variable [CharP k 2]

private theorem fiberRatio_unit : IsUnit (fiberRatio k) := by
  have h : fiberRatio k * inc _ (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]
    norm_num
  exact IsUnit.of_mul_eq_one _ h

private theorem firstChart_parameter : firstChart k (parameter k) = fiberRatio k := by
  rw [firstChart, AdjoinRoot.lift_of, RingHom.comp_apply, toLaurent_X]

private theorem firstChart_root : firstChart k (root _) = root _ :=
  AdjoinRoot.lift_root _

private def overlapFromLocalization : Localization.Away (parameter k) →+* B k :=
  Localization.awayLift (firstChart k) (parameter k)
    (firstChart_parameter k ▸ fiberRatio_unit k)

private theorem overlapFromLocalization_algebraMap (a : A k) :
    overlapFromLocalization k (algebraMap _ _ a) = firstChart k a :=
  IsLocalization.Away.lift_eq _ (firstChart_parameter k ▸ fiberRatio_unit k) _

private def laurentToLocalization : L k →+* Localization.Away (parameter k) :=
  IsLocalization.Away.lift (S := L k) X
    (g := (algebraMap (A k) (Localization.Away (parameter k))).comp (inc _))
    (IsLocalization.Away.algebraMap_isUnit (parameter k))

private theorem laurentToLocalization_toLaurent (a : k[X]) :
    laurentToLocalization k a.toLaurent =
      algebraMap (A k) (Localization.Away (parameter k)) (inc _ a) :=
  IsLocalization.Away.lift_eq X (IsLocalization.Away.algebraMap_isUnit (parameter k)) a

private def overlapToLocalization : B k →+* Localization.Away (parameter k) :=
  AdjoinRoot.lift (laurentToLocalization k) (algebraMap (A k) _ (root _)) (by
    have ht : laurentToLocalization k (LaurentPolynomial.T 1) =
        algebraMap _ _ (parameter k) :=
      (congrArg (laurentToLocalization k) toLaurent_X).symm.trans
        (laurentToLocalization_toLaurent k X)
    have hh := congrArg (algebraMap (A k) (Localization.Away (parameter k))) (fermatEquation k)
    simpa only [cubic, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, eval₂_one, map_add, map_pow,
      map_one, map_zero, ht, add_comm (_ ^ 3)] using hh)

private theorem overlapToLocalization_of (a : L k) :
    overlapToLocalization k (inc _ a) = laurentToLocalization k a :=
  AdjoinRoot.lift_of _

private theorem overlapToLocalization_root :
    overlapToLocalization k (root _) = algebraMap (A k) _ (root _) :=
  AdjoinRoot.lift_root _

private theorem overlapToLocalization_comp_firstChart :
    (overlapToLocalization k).comp (firstChart k) = algebraMap _ _ := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, firstChart, AdjoinRoot.lift_of,
      overlapToLocalization_of, laurentToLocalization_toLaurent]
  · simp only [RingHom.comp_apply, firstChart_root, overlapToLocalization_root]

private theorem overlapFromLocalization_comp_to :
    (overlapFromLocalization k).comp (overlapToLocalization k) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, RingHom.id_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      overlapToLocalization_of, laurentToLocalization_toLaurent, overlapFromLocalization_algebraMap,
      firstChart, AdjoinRoot.lift_of]
  · simp only [RingHom.comp_apply, RingHom.id_apply, overlapToLocalization_root,
      overlapFromLocalization_algebraMap, firstChart_root]

private theorem overlapToLocalization_comp_from :
    (overlapToLocalization k).comp (overlapFromLocalization k) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (parameter k))
  exact RingHom.ext fun a ↦ by
    simp only [RingHom.comp_apply, RingHom.id_apply, overlapFromLocalization_algebraMap]
    exact RingHom.congr_fun (overlapToLocalization_comp_firstChart k) a

private def overlapLocalization : B k ≃+* Localization.Away (parameter k) where
  toFun := overlapToLocalization k
  invFun := overlapFromLocalization k
  left_inv a := RingHom.congr_fun (overlapFromLocalization_comp_to k) a
  right_inv a := RingHom.congr_fun (overlapToLocalization_comp_from k) a
  map_mul' := map_mul _
  map_add' := map_add _

end OverlapGeometry
section IncidenceCoordinates

variable [CharP k 2]

set_option maxHeartbeats 800000 in
private theorem surjective_polynomial_chart {S : Type*} [CommRing S] [Algebra k S]
    (φ : S →ₐ[k] (A k)[X]) (b c u : S)
    (hb : φ b = C (parameter k)) (hc : φ c = C (root _)) (hu : φ u = X) :
    Function.Surjective φ := by
  let a : k[X] →+* S := Polynomial.eval₂RingHom (algebraMap k S) b
  let r : k[X][X] →+* S := Polynomial.eval₂RingHom a c
  let w : k[X][X][X] →+* S := Polynomial.eval₂RingHom r u
  let p : k[X][X] := cubic (1 + (X : k[X]) ^ 3)
  have h : φ.toRingHom.comp w = Polynomial.mapRingHom (AdjoinRoot.mk p) := by
    apply Polynomial.ringHom_ext
    · intro F
      simp only [w, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Polynomial.coe_mapRingHom, Polynomial.map_C]
      suffices H : φ.toRingHom.comp r = C.comp (AdjoinRoot.mk p) from
        RingHom.congr_fun H F
      apply Polynomial.ringHom_ext
      · intro G
        simp only [r, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        change φ (a G) = C (AdjoinRoot.of p G)
        suffices H : φ.toRingHom.comp a = C.comp (AdjoinRoot.of p) from RingHom.congr_fun H G
        apply Polynomial.ringHom_ext
        · intro x
          simp [a, ← IsScalarTower.algebraMap_eq]
          rfl
        · simpa [a, parameter, p] using hb
      · rw [RingHom.comp_apply, RingHom.comp_apply]
        change φ (r X) = C (root (1 + (X : k[X]) ^ 3))
        rw [show r X = c from Polynomial.eval₂_X _ _]
        exact hc
    · simpa [w] using hu
  intro x
  obtain ⟨q, hq⟩ := Polynomial.map_surjective (AdjoinRoot.mk p)
    AdjoinRoot.mk_surjective x
  exact ⟨w q, (RingHom.congr_fun h q).trans hq⟩

private def incidenceCoordinates (a b c x y : (A k)[X]) : Fin 9 → (A k)[X] :=
  ![a, a * b, a * c, x, x * b, x * c, y, y * b, y * c]

private def swappedCoordinates (a b c x y : (A k)[X]) : Fin 9 → (A k)[X] :=
  ![a * b, a, a * c, x * b, x, x * c, y * b, y, y * c]

private def leftT : Fin 9 → (A k)[X] :=
  incidenceCoordinates k 1 (C (parameter k)) (C (root _)) X (X * C (parameter k))

private def leftU : Fin 9 → (A k)[X] :=
  incidenceCoordinates k X (C (parameter k)) (C (root _)) 1 (C (parameter k))

private def rightT : Fin 9 → (A k)[X] :=
  swappedCoordinates k 1 (C (parameter k)) (C (root _)) (X * C (parameter k)) X

private def rightV : Fin 9 → (A k)[X] :=
  swappedCoordinates k X (C (parameter k)) (C (root _)) (C (parameter k)) 1

private theorem leftT_surjective : Function.Surjective
    (MvPolynomial.aeval (R := k) (fun j : {j : Fin 9 // j ≠ 0} ↦ leftT k j.1)) := by
  apply surjective_polynomial_chart k _ (MvPolynomial.X ⟨1, by decide⟩)
    (MvPolynomial.X ⟨2, by decide⟩) (MvPolynomial.X ⟨3, by decide⟩)
  all_goals simp [leftT, incidenceCoordinates]

private theorem leftU_surjective : Function.Surjective
    (MvPolynomial.aeval (R := k) (fun j : {j : Fin 9 // j ≠ 3} ↦ leftU k j.1)) := by
  apply surjective_polynomial_chart k _ (MvPolynomial.X ⟨4, by decide⟩)
    (MvPolynomial.X ⟨5, by decide⟩) (MvPolynomial.X ⟨0, by decide⟩)
  all_goals simp [leftU, incidenceCoordinates]

private theorem rightT_surjective : Function.Surjective
    (MvPolynomial.aeval (R := k) (fun j : {j : Fin 9 // j ≠ 1} ↦ rightT k j.1)) := by
  apply surjective_polynomial_chart k _ (MvPolynomial.X ⟨0, by decide⟩)
    (MvPolynomial.X ⟨2, by decide⟩) (MvPolynomial.X ⟨7, by decide⟩)
  all_goals simp [rightT, swappedCoordinates]

private theorem rightV_surjective : Function.Surjective
    (MvPolynomial.aeval (R := k) (fun j : {j : Fin 9 // j ≠ 7} ↦ rightV k j.1)) := by
  apply surjective_polynomial_chart k _ (MvPolynomial.X ⟨6, by decide⟩)
    (MvPolynomial.X ⟨8, by decide⟩) (MvPolynomial.X ⟨1, by decide⟩)
  all_goals simp [rightV, swappedCoordinates]

end IncidenceCoordinates



section CommonField

variable [CharP k 2]

private theorem parameter_ne_zero : parameter k ≠ 0 := by
  intro h
  have e := coord_term (1 + (X : k[X]) ^ 3) X 0 0
  simp only [Fin.val_zero, pow_zero, mul_one, if_true] at e
  rw [show inc _ (X : k[X]) = parameter k from rfl, h, map_zero] at e
  exact X_ne_zero e.symm

private instance : IsDomain (A k) := fermatChart_domain k

private instance : IsDomain (B k) :=
  letI := Localization.Away.isDomain (parameter_ne_zero k)
  (overlapLocalization k).toMulEquiv.isDomain _

private instance : IsDomain (LaurentPolynomial (B k)) :=
  IsLocalization.Away.isDomain _ (X_ne_zero : (X : (B k)[X]) ≠ 0)

private abbrev commonRing := LaurentPolynomial (B k)

private abbrev commonField := FractionRing (commonRing k)

private theorem firstChart_injective : Function.Injective (firstChart k) := by
  have hh : Function.Injective (algebraMap (A k) (Localization.Away (parameter k))) := by
    apply IsLocalization.injective (M := Submonoid.powers (parameter k))
    exact powers_le_nonZeroDivisors_of_noZeroDivisors (parameter_ne_zero k)
  intro a b hab
  apply hh
  apply (overlapLocalization k).symm.injective
  change overlapFromLocalization k (algebraMap _ _ a) =
    overlapFromLocalization k (algebraMap _ _ b)
  rwa [overlapFromLocalization_algebraMap, overlapFromLocalization_algebraMap]

private theorem secondChart_injective : Function.Injective (secondChart k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have ht : IsUnit (LaurentPolynomial.T (-1) : L k) :=
    ⟨⟨LaurentPolynomial.T (-1), LaurentPolynomial.T 1,
        by rw [← LaurentPolynomial.T_add]; norm_num,
        by rw [← LaurentPolynomial.T_add]; norm_num⟩, rfl⟩
  have h (j : Fin 3) : coord _ j z = 0 := by
    have e := coord_map (reversed k) (secondChart k) (AdjoinRoot.lift_comp_of _) _
      (AdjoinRoot.lift_root _) z j
    rw [hz, map_zero] at e
    have e' := (ht.pow (j : ℕ)).mul_right_cancel (e.symm.trans (zero_mul _).symm)
    apply Polynomial.toLaurent_injective
    apply (LaurentPolynomial.invert (R := k)).injective
    rw [map_zero]
    change reversed k ((coord _ j) z) = 0
    exact e'
  rw [← cubic_expansion _ z]
  simp only [h, map_zero, zero_mul, Finset.sum_const_zero]

private theorem fiberRatio_mul_inverse :
    fiberRatio k * inc _ (LaurentPolynomial.T (-1)) = 1 := by
  rw [← map_mul, ← LaurentPolynomial.T_add]
  norm_num

private def scaleVariable (q : B k) : (B k)[X] →+* (B k)[X] :=
  Polynomial.eval₂RingHom Polynomial.C (C q * X)

private theorem scaleVariable_injective (q r : B k) (h : q * r = 1) :
    Function.Injective (scaleVariable k q) := by
  have e : (scaleVariable k r).comp (scaleVariable k q) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro b
      simp [scaleVariable]
    · simp only [RingHom.comp_apply, scaleVariable, coe_eval₂RingHom, eval₂_X,
        map_mul, eval₂_C, RingHom.id_apply]
      rw [← mul_assoc, ← C_mul, h, map_one, one_mul]
  exact Function.LeftInverse.injective (RingHom.congr_fun e)

private def branchCoeff (i : Fin 4) : A k →+* B k :=
  ![firstChart k, firstChart k, secondChart k, secondChart k] i

private def branchScale (i : Fin 4) : B k :=
  ![1, 1, fiberRatio k, inc _ (LaurentPolynomial.T (-1))] i

private def branchInvert (i : Fin 4) : commonRing k ≃ₐ[B k] commonRing k :=
  ![AlgEquiv.refl, LaurentPolynomial.invert, AlgEquiv.refl, LaurentPolynomial.invert] i

private def commonRingMap (i : Fin 4) : (A k)[X] →+* commonRing k :=
  (branchInvert k i).toRingHom.comp (Polynomial.toLaurent.comp
    ((scaleVariable k (branchScale k i)).comp (Polynomial.mapRingHom (branchCoeff k i))))

private theorem commonRingMap_injective (i : Fin 4) :
    Function.Injective (commonRingMap k i) := by
  apply (branchInvert k i).injective.comp
  apply Polynomial.toLaurent_injective.comp
  refine Function.Injective.comp (g := scaleVariable k (branchScale k i))
    (f := Polynomial.mapRingHom (branchCoeff k i)) ?_ ?_
  · fin_cases i
    · exact scaleVariable_injective k 1 1 (one_mul _)
    · exact scaleVariable_injective k 1 1 (one_mul _)
    · exact scaleVariable_injective k _ _ (fiberRatio_mul_inverse k)
    · exact scaleVariable_injective k _ _ ((mul_comm _ _).trans (fiberRatio_mul_inverse k))
  · apply Polynomial.map_injective
    fin_cases i
    · exact firstChart_injective k
    · exact firstChart_injective k
    · exact secondChart_injective k
    · exact secondChart_injective k

private theorem branchCoeff_algebraMap (i : Fin 4) (a : k) :
    branchCoeff k i (algebraMap k (A k) a) = algebraMap k (B k) a := by
  have h₁ : firstChart k (algebraMap k (A k) a) = algebraMap k (B k) a := by
    change firstChart k (inc _ (C a)) = inc _ (LaurentPolynomial.C a)
    rw [firstChart, AdjoinRoot.lift_of]
    simp
  have h₂ : secondChart k (algebraMap k (A k) a) = algebraMap k (B k) a := by
    change secondChart k (inc _ (C a)) = inc _ (LaurentPolynomial.C a)
    rw [secondChart, AdjoinRoot.lift_of]
    simp [reversed]
  fin_cases i <;> assumption

private def genericBranch (i : Fin 4) : (A k)[X] →ₐ[k] commonField k where
  toRingHom := (algebraMap (commonRing k) (commonField k)).comp (commonRingMap k i)
  commutes' a := by
    change algebraMap (commonRing k) (commonField k)
      (commonRingMap k i (algebraMap k (A k)[X] a)) = _
    have h : commonRingMap k i (algebraMap k (A k)[X] a) = algebraMap k (commonRing k) a := by
      change (branchInvert k i) (Polynomial.toLaurent
        (scaleVariable k (branchScale k i) (Polynomial.map (branchCoeff k i)
          (C (algebraMap k (A k) a))))) =
        algebraMap (B k) (commonRing k) (algebraMap k (B k) a)
      rw [Polynomial.map_C]
      simp only [scaleVariable, coe_eval₂RingHom, eval₂_C, branchCoeff_algebraMap,
        Polynomial.toLaurent_C]
      exact (branchInvert k i).commutes _
    rw [h]
    exact (IsScalarTower.algebraMap_apply k (commonRing k) (commonField k) a).symm

private theorem genericBranch_injective (i : Fin 4) : Function.Injective (genericBranch k i) :=
  (IsFractionRing.injective _ _).comp (commonRingMap_injective k i)

end CommonField

section GenericCoordinates

variable [CharP k 2]

private abbrev genericB : commonField k := algebraMap (B k) (commonField k) (fiberRatio k)
private abbrev genericC : commonField k := algebraMap (B k) (commonField k) (root _)
private abbrev genericT : commonField k :=
  algebraMap (commonRing k) (commonField k) (LaurentPolynomial.T 1)

private theorem genericB_ne_zero : genericB k ≠ 0 :=
  ((fiberRatio_unit k).map (algebraMap (B k) (commonField k))).ne_zero

private theorem genericT_ne_zero : genericT k ≠ 0 := by
  have h : (LaurentPolynomial.T 1 : commonRing k) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]
    norm_num
  intro ht
  have hh := congrArg (algebraMap (commonRing k) (commonField k)) h
  rw [map_mul, map_one, show algebraMap (commonRing k) (commonField k) (LaurentPolynomial.T 1) = 0 from ht, zero_mul] at hh
  exact zero_ne_one hh

private theorem genericB_inverse :
    algebraMap (B k) (commonField k) (inc _ (LaurentPolynomial.T (-1))) =
      (genericB k)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, ← map_mul, fiberRatio_mul_inverse k, map_one]

private theorem genericT_inverse :
    algebraMap (commonRing k) (commonField k) (LaurentPolynomial.T (-1)) =
      (genericT k)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_mul, ← LaurentPolynomial.T_add]
  norm_num

private theorem genericBranch_C (i : Fin 4) (a : A k) :
    genericBranch k i (C a) = algebraMap (B k) (commonField k) (branchCoeff k i a) := by
  change algebraMap (commonRing k) (commonField k)
    ((branchInvert k i) (Polynomial.toLaurent (scaleVariable k (branchScale k i)
      (Polynomial.map (branchCoeff k i) (C a))))) = _
  rw [Polynomial.map_C]
  simp only [scaleVariable, coe_eval₂RingHom, eval₂_C, Polynomial.toLaurent_C]
  change algebraMap (commonRing k) (commonField k)
    ((branchInvert k i) (algebraMap (B k) (commonRing k) (branchCoeff k i a))) = _
  rw [(branchInvert k i).commutes]
  exact (IsScalarTower.algebraMap_apply (B k) (commonRing k) (commonField k) _).symm

set_option maxHeartbeats 1200000 in
private theorem genericBranch_parameter (i : Fin 4) :
    genericBranch k i (C (parameter k)) =
      ![genericB k, genericB k, (genericB k)⁻¹, (genericB k)⁻¹] i := by
  rw [genericBranch_C]
  have h : secondChart k (parameter k) =
      inc (1 + (LaurentPolynomial.T 1 : L k) ^ 3) (LaurentPolynomial.T (-1)) := by
    change AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ (X : k[X])) = _
    rw [AdjoinRoot.lift_of]
    change inc (1 + (LaurentPolynomial.T 1 : L k) ^ 3) (reversed k X) = _
    rw [reversed_X]
  fin_cases i <;> simp [branchCoeff, firstChart_parameter, h, genericB_inverse]

set_option maxHeartbeats 1200000 in
private theorem genericBranch_root (i : Fin 4) :
    genericBranch k i (C (root _)) =
      ![genericC k, genericC k, (genericB k)⁻¹ * genericC k, (genericB k)⁻¹ * genericC k] i := by
  rw [genericBranch_C]
  have h : secondChart k (root _) = inc _ (LaurentPolynomial.T (-1)) * root _ :=
    AdjoinRoot.lift_root _
  fin_cases i <;> simp [branchCoeff, firstChart_root, h, map_mul, genericB_inverse]

set_option maxHeartbeats 1200000 in
private theorem genericBranch_variable (i : Fin 4) :
    genericBranch k i X =
      ![genericT k, (genericT k)⁻¹, genericB k * genericT k,
        (genericB k)⁻¹ * (genericT k)⁻¹] i := by
  change algebraMap (commonRing k) (commonField k)
    ((branchInvert k i) (Polynomial.toLaurent (scaleVariable k (branchScale k i)
      (Polynomial.map (branchCoeff k i) X)))) = _
  simp only [Polynomial.map_X, scaleVariable, coe_eval₂RingHom, eval₂_X,
    map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X]
  change algebraMap (commonRing k) (commonField k)
    ((branchInvert k i) (algebraMap (B k) (commonRing k) (branchScale k i))) *
      algebraMap (commonRing k) (commonField k) ((branchInvert k i) (LaurentPolynomial.T 1)) = _
  rw [(branchInvert k i).commutes, ← IsScalarTower.algebraMap_apply (B k)]
  fin_cases i <;>
    simp [branchScale, branchInvert, LaurentPolynomial.invert_T,
      genericB_inverse, genericT_inverse]

end GenericCoordinates

end
end OMA.CubicTest

namespace OMA.ProjectiveChart

open MvPolynomial HomogeneousLocalization

noncomputable section

universe v

variable {k : Type u} {σ : Type v} [Field k] [DecidableEq σ]

private abbrev grading (k σ : Type*) [Field k] := MvPolynomial.homogeneousSubmodule σ k

noncomputable local instance : GradedAlgebra (grading k σ) := MvPolynomial.gradedAlgebra

abbrev Chart (i : σ) := Away (grading k σ) (MvPolynomial.X i)

private def constants (i : σ) : k →+* Chart (k := k) i :=
  (fromZeroRingHom (grading k σ) (Submonoid.powers (MvPolynomial.X i))).comp
    ((GradedRing.projZeroRingHom' (grading k σ)).comp MvPolynomial.C)

private def ratio (i j : σ) : Chart (k := k) i :=
  Away.mk (grading k σ) (isHomogeneous_X k i) 1 (MvPolynomial.X j)
    (by simpa using isHomogeneous_X k j)

private def allRatios (i : σ) : MvPolynomial σ k →+* Chart (k := k) i :=
  eval₂Hom (constants i) (ratio i)

def chartMap (i : σ) : MvPolynomial {j : σ // j ≠ i} k →+* Chart (k := k) i :=
  eval₂Hom (constants i) (fun j ↦ ratio i j.1)

private def dehom (i : σ) : MvPolynomial σ k →+* MvPolynomial {j : σ // j ≠ i} k :=
  eval₂Hom MvPolynomial.C (fun j ↦ if h : j ≠ i then MvPolynomial.X ⟨j, h⟩ else 1)

private theorem dehom_X_self (i : σ) : dehom (k := k) i (MvPolynomial.X i) = 1 := by
  simp [dehom]

def chartInv (i : σ) : Chart (k := k) i →+* MvPolynomial {j : σ // j ≠ i} k :=
  (Localization.awayLift (dehom i) (MvPolynomial.X i) (by simp [dehom_X_self])).comp (algebraMap _ _)

private theorem chartInv_mk (i : σ) (n : ℕ) (p : MvPolynomial σ k)
    (hp : p ∈ grading k σ (n • 1)) :
    chartInv i (Away.mk (grading k σ) (isHomogeneous_X k i) n p hp) = dehom i p := by
  change Localization.awayLift (dehom i) (MvPolynomial.X i) (by simp [dehom_X_self])
    (Localization.mk p ⟨MvPolynomial.X i ^ n, n, rfl⟩) = dehom i p
  simpa only [one_pow, mul_one] using Localization.awayLift_mk (dehom i) (MvPolynomial.X i) p 1
    (by rw [dehom_X_self, one_mul]) n

private theorem constants_eq_mk (i : σ) (a : k) : constants i a =
    Away.mk (grading k σ) (isHomogeneous_X k i) 0 (MvPolynomial.C a)
      (by simpa using isHomogeneous_C σ a) := by
  apply val_injective
  simp only [constants, RingHom.comp_apply, Away.val_mk, pow_zero]
  change Localization.mk _ _ = Localization.mk (MvPolynomial.C a) _
  congr 1
  exact DirectSum.decompose_of_mem_same _ (isHomogeneous_C σ a)

theorem leftInverse_chartInv (i : σ) : Function.LeftInverse (chartInv (k := k) i) (chartMap i) := by
  have h : (chartInv i).comp (chartMap i) = RingHom.id (MvPolynomial {j : σ // j ≠ i} k) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, chartMap, eval₂Hom_C, constants_eq_mk, chartInv_mk]
      simp [dehom]
    · intro j
      rw [RingHom.comp_apply, chartMap, eval₂Hom_X', ratio, chartInv_mk]
      simp [dehom, j.property]
  exact fun p ↦ RingHom.congr_fun h p

private theorem ratio_self (i : σ) : ratio (k := k) i i = 1 := by
  apply val_injective
  erw [HomogeneousLocalization.val_one]
  change Localization.mk (MvPolynomial.X i)
    (⟨MvPolynomial.X i ^ 1, 1, rfl⟩ : Submonoid.powers (MvPolynomial.X (R := k) i)) = 1
  have he : (⟨MvPolynomial.X i ^ 1, 1, rfl⟩ : Submonoid.powers (MvPolynomial.X (R := k) i)) =
      ⟨MvPolynomial.X i, Submonoid.mem_powers _⟩ := Subtype.ext (pow_one _)
  rw [he, Localization.mk_eq_mk']
  exact IsLocalization.mk'_self (Localization.Away (MvPolynomial.X (R := k) i))
    (Submonoid.mem_powers (MvPolynomial.X (R := k) i))

private theorem allRatios_factor (i : σ) : allRatios (k := k) i = (chartMap i).comp (dehom i) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [allRatios, chartMap, dehom]
  · intro j
    by_cases h : j = i
    · subst j
      simp [allRatios, dehom_X_self, ratio_self]
    · simp [allRatios, chartMap, dehom, h]

private theorem allRatios_apply_homogeneous (i : σ) (n : ℕ) (p : MvPolynomial σ k)
    (hp : p ∈ grading k σ (n • 1)) :
    allRatios i p = Away.mk (grading k σ) (isHomogeneous_X k i) n p hp := by
  let x := MvPolynomial.X (R := k) i
  let ι := algebraMap (MvPolynomial σ k) (Localization.Away x)
  let d := IsLocalization.Away.invSelf (S := Localization.Away x) x
  let ρ : MvPolynomial σ k →+* Localization.Away x :=
    (algebraMap (Chart (k := k) i) (Localization.Away x)).comp (allRatios i)
  have hρ : ρ = eval₂Hom (ι.comp MvPolynomial.C) (fun j ↦ ι (MvPolynomial.X j) * d) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [ρ, RingHom.comp_apply, allRatios, eval₂Hom_C, constants_eq_mk,
        HomogeneousLocalization.algebraMap_apply, Away.val_mk, pow_zero]
      rfl
    · intro j
      simp only [ρ, RingHom.comp_apply, allRatios, eval₂Hom_X', ratio,
        HomogeneousLocalization.algebraMap_apply, Away.val_mk, pow_one]
      change Localization.mk (MvPolynomial.X j) (⟨x ^ 1, 1, rfl⟩ : Submonoid.powers x) = _
      have he : (⟨x ^ 1, 1, rfl⟩ : Submonoid.powers x) =
          ⟨x, Submonoid.mem_powers _⟩ := Subtype.ext (pow_one _)
      rw [he, Localization.mk_eq_mk']
      simp [ι, d, IsLocalization.Away.invSelf, IsLocalization.mul_mk'_eq_mk'_of_mul]
  have hδ (s : σ →₀ ℕ) (hs : s ∈ p.support) : ∑ j ∈ s.support, s j = n := by
    have hh := (show p.IsHomogeneous (n • 1) from hp) (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hh
  have hc (s : σ →₀ ℕ) (hs : s ∈ p.support) :
      ρ (monomial s (coeff s p)) = ι (monomial s (coeff s p)) * d ^ n := by
    rw [hρ, eval₂Hom_monomial, monomial_eq, map_mul, Finsupp.prod]
    simp only [RingHom.comp_apply, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      hδ s hs, Finsupp.prod, map_prod, map_pow, mul_assoc]
  apply val_injective
  change ρ p = Localization.mk p (⟨x ^ n, n, rfl⟩ : Submonoid.powers x)
  have hl : ρ p = ι p * d ^ n := by
    calc
      ρ p = ∑ s ∈ p.support, ρ (monomial s (coeff s p)) :=
        (congrArg ρ p.as_sum).trans (map_sum _ _ _)
      _ = ∑ s ∈ p.support, ι (monomial s (coeff s p)) * d ^ n := Finset.sum_congr rfl hc
      _ = ι p * d ^ n := by rw [← Finset.sum_mul, ← map_sum, ← p.as_sum]
  rw [hl, Localization.mk_eq_mk', IsLocalization.eq_mk'_iff_mul_eq]
  change ι p * d ^ n * ι (x ^ n) = ι p
  rw [map_pow, mul_assoc, ← mul_pow, mul_comm d, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

theorem chartMap_surjective (i : σ) : Function.Surjective (chartMap (k := k) i) := by
  intro a
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ (isHomogeneous_X k i) a
  refine ⟨dehom i p, ?_⟩
  exact (RingHom.congr_fun (allRatios_factor i) p).symm.trans
    (allRatios_apply_homogeneous i n p hp)

def equivalence (i : σ) : MvPolynomial {j : σ // j ≠ i} k ≃+* Chart (k := k) i :=
  RingEquiv.ofBijective (chartMap i) ⟨(leftInverse_chartInv i).injective, chartMap_surjective i⟩

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_370264
open scoped AlgebraicGeometry

private theorem irrelevant_le_variables :
    (HomogeneousIdeal.irrelevant (grading k σ)).toIdeal ≤ idealOfVars σ k := by
  rw [HomogeneousIdeal.irrelevant_eq_span, Ideal.span_le]
  intro p hp
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
  obtain ⟨hpos, h⟩ := Set.mem_iUnion.mp hn
  change p ∈ idealOfVars σ k
  rw [← pow_one (idealOfVars σ k), mem_pow_idealOfVars_iff]
  intro m hm
  have hd := (show p.IsHomogeneous n from h) (mem_support_iff.mp hm)
  have : Finsupp.degree m = n := by
    change (∑ j ∈ m.support, m j) = n
    simpa [Finsupp.weight_apply, Finsupp.sum] using hd
  exact hpos.trans_le this.ge

def standardCover : (Proj (grading k σ)).AffineOpenCover :=
  Proj.affineOpenCoverOfIrrelevantLESpan (grading k σ) MvPolynomial.X
    (isHomogeneous_X k) (fun _ ↦ Nat.one_pos) irrelevant_le_variables

def standardChart (i : σ) :
    Spec (.of (MvPolynomial {j : σ // j ≠ i} k)) ⟶ Proj (grading k σ) :=
  Spec.map (CommRingCat.ofHom (equivalence i).symm.toRingHom) ≫
    (standardCover (k := k) (σ := σ)).f i

private theorem projectivePlane_dimension :
    1 < topologicalKrullDim (projectiveSpace k 2) := by
  let i : Fin (2 + 1) := 0
  let g := standardChart (k := k) i
  let e := (equivalence (k := k) i).symm.toCommRingCatIso
  haveI : IsIso (Spec.map e.hom) := inferInstance
  have hi := (standardCover (k := k) (σ := Fin 3)).map_prop i
  letI := hi
  have he := (Spec.map e.hom).isOpenEmbedding.isInducing
  have hf := ((standardCover (k := k) (σ := Fin 3)).f i).isOpenEmbedding.isInducing
  have h := (hf.comp he).topologicalKrullDim_le
  rw [show topologicalKrullDim (Spec (.of (MvPolynomial {j : Fin 3 // j ≠ i} k))) =
      ringKrullDim (MvPolynomial {j : Fin 3 // j ≠ i} k) from
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _] at h
  apply lt_of_lt_of_le _ h
  apply lt_of_lt_of_le _ (ringKrullDim_add_enatCard_le_ringKrullDim_mvPolynomial (R := k)
    {j : Fin 3 // j ≠ i})
  rw [ringKrullDim_eq_zero_of_field, zero_add]
  have hc : ENat.card {j : Fin 3 // j ≠ i} = 2 := by
    have : Fintype.card {j : Fin 3 // j ≠ i} = 2 := by decide
    rw [ENat.card_eq_coe_fintype_card, this, Nat.cast_ofNat]
  rw [hc]
  decide

section Transitions

variable {F : Type (max u v)} [Field F] [Algebra k F] (w : σ → F)

private abbrev evaluate := MvPolynomial.eval₂Hom (algebraMap k F) w

private def evalAway (p : MvPolynomial σ k) (h : evaluate w p ≠ 0) :
    Away (grading k σ) p →+* F :=
  (Localization.awayLift (evaluate w) p (isUnit_iff_ne_zero.mpr h)).comp (algebraMap _ _)

private theorem evalAway_mk {d : ℕ} {p : MvPolynomial σ k} (hp : p ∈ grading k σ d)
    (hw : evaluate w p ≠ 0) (a : MvPolynomial σ k) (n : ℕ) (ha : a ∈ grading k σ (n • d)) :
    evalAway w p hw (Away.mk (grading k σ) hp n a ha) = evaluate w a * (evaluate w p)⁻¹ ^ n := by
  change Localization.awayLift (evaluate w) p (isUnit_iff_ne_zero.mpr hw)
    (Localization.mk a ⟨p ^ n, n, rfl⟩) = _
  exact Localization.awayLift_mk (evaluate w) p a _ (mul_inv_cancel₀ hw) n

private theorem evalAway_comp_awayMap {d e : ℕ} {p q r : MvPolynomial σ k}
    (hp : p ∈ grading k σ d) (hq : q ∈ grading k σ e)
    (h : r = p * q) (hp' : evaluate w p ≠ 0) (hq' : evaluate w q ≠ 0) :
    (evalAway w r (by rw [h, map_mul]; exact mul_ne_zero hp' hq')).comp
       (awayMap (grading k σ) hq h) = evalAway w p hp' := by
  subst r
  apply RingHom.ext
  intro r
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ hp r
  simp only [RingHom.comp_apply, awayMap_mk, evalAway_mk, map_mul, map_pow]
  rw [mul_inv_rev, mul_pow, mul_assoc, ← mul_assoc ((evaluate w q) ^ n),
    ← mul_pow, mul_inv_cancel₀ hq', one_pow, one_mul]

set_option maxHeartbeats 1200000 in
private theorem evalAway_ι_equal (i j : σ)
    (hi : evaluate w (MvPolynomial.X i) ≠ 0) (hj : evaluate w (MvPolynomial.X j) ≠ 0) :
    Spec.map (CommRingCat.ofHom (evalAway w (MvPolynomial.X i) hi)) ≫
      Proj.awayι (grading k σ) (MvPolynomial.X i) (isHomogeneous_X k i) Nat.one_pos =
    Spec.map (CommRingCat.ofHom (evalAway w (MvPolynomial.X j) hj)) ≫
      Proj.awayι (grading k σ) (MvPolynomial.X j) (isHomogeneous_X k j) Nat.one_pos := by
  let x := MvPolynomial.X (R := k) i
  let y := MvPolynomial.X (R := k) j
  have hx : x ∈ grading k σ 1 := isHomogeneous_X k i
  have hy : y ∈ grading k σ 1 := isHomogeneous_X k j
  have e₁ := evalAway_comp_awayMap w hx hy
    (rfl : x * y = x * y) hi hj
  have e₂ := evalAway_comp_awayMap w hy hx
    (mul_comm x y) hj hi
  have hr : evaluate w (x * y) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hi hj
  let A := grading k σ
  let Fmap := Spec.map (CommRingCat.ofHom (evalAway w (x * y) hr))
  have h₁ : Spec.map (CommRingCat.ofHom (evalAway w x hi)) =
      Fmap ≫ Spec.map (CommRingCat.ofHom (awayMap A hy (rfl : x * y = x * y))) := by
    exact (congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) e₁).symm.trans
      (Spec.map_comp (CommRingCat.ofHom (awayMap A hy (rfl : x * y = x * y)))
        (CommRingCat.ofHom (evalAway w (x * y) hr)))
  have h₂ : Spec.map (CommRingCat.ofHom (evalAway w y hj)) =
      Fmap ≫ Spec.map (CommRingCat.ofHom (awayMap A hx (mul_comm x y))) := by
    exact (congrArg (fun g ↦ Spec.map (CommRingCat.ofHom g)) e₂).symm.trans
      (Spec.map_comp (CommRingCat.ofHom (awayMap A hx (mul_comm x y)))
        (CommRingCat.ofHom (evalAway w (x * y) hr)))
  change Spec.map (CommRingCat.ofHom (evalAway w x hi)) ≫ Proj.awayι A x hx _ =
    Spec.map (CommRingCat.ofHom (evalAway w y hj)) ≫ Proj.awayι A y hy _
  rw [h₁, h₂, Category.assoc, Category.assoc]
  exact congrArg (Fmap ≫ ·)
    ((Proj.SpecMap_awayMap_awayι A hx Nat.one_pos hy rfl).trans
      (Proj.SpecMap_awayMap_awayι A hy Nat.one_pos hx (mul_comm x y)).symm)

end Transitions

private theorem spec_comp_ring {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    Spec.map (CommRingCat.ofHom (g.comp f)) =
      Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) :=
  Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)

section Coordinates

variable {D E : Type (max u v)} [CommRing D] [Algebra k D] [CommRing E] [Algebra k E]

private def coordRing (i : σ) (w : σ → D) : Chart (k := k) i →+* D :=
  (MvPolynomial.aeval (R := k) (fun j : {j : σ // j ≠ i} ↦ w j.1)).toRingHom.comp (chartInv i)

private theorem coordRing_constants (i : σ) (w : σ → D) (a : k) :
    coordRing (k := k) i w (constants i a) = algebraMap k D a := by
  rw [constants_eq_mk]
  change (MvPolynomial.aeval _ : _ →ₐ[k] D) (chartInv i _) = _
  rw [chartInv_mk]
  simp [dehom]

private theorem coordRing_ratio (i j : σ) (w : σ → D) (h : w i = 1) :
    coordRing (k := k) i w (ratio (k := k) i j) = w j := by
  by_cases e : j = i
  · subst j
    rw [ratio_self, map_one, h]
  · change (MvPolynomial.aeval _ : _ →ₐ[k] D) (chartInv i _) = _
    rw [ratio, chartInv_mk]
    simp [dehom, e]

private theorem chartRing_ext (i : σ) {r s : Chart (k := k) i →+* D}
    (hc : ∀ a, r (constants i a) = s (constants i a))
    (hx : ∀ j, j ≠ i → r (ratio (k := k) i j) = s (ratio (k := k) i j)) : r = s := by
  apply RingHom.ext
  intro y
  obtain ⟨p, rfl⟩ := chartMap_surjective i y
  have H : r.comp (chartMap i) = s.comp (chartMap i) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, chartMap, eval₂Hom_C]
      exact hc a
    · intro j
      simp only [RingHom.comp_apply, chartMap, eval₂Hom_X']
      exact hx j j.property
  exact RingHom.congr_fun H p

private def coordinates (i : σ) (w : σ → D) :
    Spec (.of D) ⟶ Proj (grading k σ) :=
  Spec.map (CommRingCat.ofHom (coordRing (k := k) i w)) ≫ (standardCover (k := k) (σ := σ)).f i

private theorem coordinates_comp (i : σ) (w : σ → D) (wi : w i = 1) (φ : D →ₐ[k] E) :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ coordinates (k := k) i w =
      coordinates (k := k) i (fun j ↦ φ (w j)) := by
  have H : φ.toRingHom.comp (coordRing (k := k) i w) = coordRing (k := k) i (fun j ↦ φ (w j)) := by
    apply chartRing_ext
    · intro a
      simp [coordRing_constants]
    · intro j _
      rw [RingHom.comp_apply, coordRing_ratio i j w wi,
        coordRing_ratio i j _ (by rw [wi, map_one])]
      rfl
  unfold coordinates
  let j := (standardCover (k := k) (σ := σ)).f i
  let c := coordRing (k := k) i w
  change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom c) ≫ j = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ j) (spec_comp_ring c φ.toRingHom).symm).trans
      (congrArg (fun r ↦ Spec.map (CommRingCat.ofHom r) ≫ j) H))

private theorem coordRing_homogeneous (i : σ) (w : σ → D) (wi : w i = 1)
    (n : ℕ) (p : MvPolynomial σ k) (hp : p ∈ grading k σ (n • 1)) :
    coordRing (k := k) i w (Away.mk (grading k σ) (isHomogeneous_X k i) n p hp) =
      MvPolynomial.aeval (R := k) w p := by
  rw [← allRatios_apply_homogeneous i n p hp]
  have H : (coordRing (k := k) i w).comp (allRatios (k := k) i) = (MvPolynomial.aeval (R := k) w).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [allRatios, coordRing_constants]
    · intro j
      simp [allRatios, coordRing_ratio i j w wi]
  exact RingHom.congr_fun H p

private theorem coordinates_base {D₀ : Type u} [CommRing D₀] [Algebra k D₀] {n : ℕ} (i : Fin (n + 1)) (w : Fin (n + 1) → D₀) :
    coordinates (k := k) i w ≫ projectiveSpaceToBase k n =
      Spec.map (CommRingCat.ofHom (algebraMap k D₀)) := by
  let A := grading k (Fin (n + 1))
  let c : k →+* A 0 := (GradedRing.projZeroRingHom' A).comp MvPolynomial.C
  let e : A 0 →+* Chart (k := k) i :=
    fromZeroRingHom A (Submonoid.powers (MvPolynomial.X i))
  have h : e.comp c = constants i := rfl
  have h' : (coordRing (k := k) i w).comp (constants i) = algebraMap k D₀ :=
    RingHom.ext (coordRing_constants i w)
  have hi : ((standardCover (k := k) (σ := Fin (n + 1))).f i) ≫
      Proj.toSpecZero A = Spec.map (CommRingCat.ofHom e) :=
    Proj.awayι_toSpecZero (𝒜 := A) _ (isHomogeneous_X k i) Nat.one_pos
  have he : (standardCover (k := k) (σ := Fin (n + 1))).f i ≫
      projectiveSpaceToBase k n = Spec.map (CommRingCat.ofHom (constants i)) := by
    change _ ≫ Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom c) = _
    rw [← Category.assoc, hi]
    exact (spec_comp_ring c e).symm
  let m := Spec.map (CommRingCat.ofHom (coordRing (k := k) i w))
  let j : Spec (.of (Chart (k := k) i)) ⟶ projectiveSpace k n :=
    (standardCover (k := k) (σ := Fin (n + 1))).f i
  let y := projectiveSpaceToBase k n
  change (m ≫ j) ≫ y = _
  calc
    _ = m ≫ (j ≫ y) := Category.assoc m j y
    _ = m ≫ Spec.map (CommRingCat.ofHom (constants i)) := congrArg (m ≫ ·) he
    _ = _ := (spec_comp_ring (constants i) (coordRing (k := k) i w)).symm.trans
      (congrArg (fun r ↦ Spec.map (CommRingCat.ofHom r)) h')

end Coordinates


section CoordinateTransitions

variable {F : Type (max u v)} [Field F] [Algebra k F]

private theorem normalized_coordinates (w : σ → F) (i : σ) (hi : w i ≠ 0)
    (z : σ → F) (hz : ∀ j, z j = w j * (w i)⁻¹) :
    coordinates (k := k) i z =
      Spec.map (CommRingCat.ofHom (evalAway w (MvPolynomial.X i)
        (by simpa [evaluate] using hi))) ≫
        (standardCover (k := k) (σ := σ)).f i := by
  have hzi : z i = 1 := (hz i).trans (mul_inv_cancel₀ hi)
  have H : coordRing (k := k) i z = evalAway w (MvPolynomial.X i)
      (by simpa [evaluate] using hi) := by
    apply chartRing_ext
    · intro a
      rw [coordRing_constants, constants_eq_mk]
      symm
      exact (evalAway_mk w (show MvPolynomial.X i ∈ grading k σ 1 from isHomogeneous_X k i)
        (by simpa [evaluate] using hi) (MvPolynomial.C a) 0
        (by simpa using isHomogeneous_C σ a)).trans (by simp [evaluate])
    · intro j _
      rw [coordRing_ratio (k := k) i j z hzi, hz, ratio]
      symm
      exact (evalAway_mk w (show MvPolynomial.X i ∈ grading k σ 1 from isHomogeneous_X k i)
        (by simpa [evaluate] using hi) (MvPolynomial.X j) 1
        (by simpa using isHomogeneous_X k j)).trans (by simp [evaluate])
  exact congrArg (fun r ↦ Spec.map (CommRingCat.ofHom r) ≫
    (standardCover (k := k) (σ := σ)).f i) H

private theorem coordinates_eq_of_normalized (w : σ → F) (i j : σ)
    (hi : w i ≠ 0) (hj : w j ≠ 0) (zi zj : σ → F)
    (hzi : ∀ l, zi l = w l * (w i)⁻¹) (hzj : ∀ l, zj l = w l * (w j)⁻¹) :
    coordinates (k := k) i zi = coordinates (k := k) j zj := by
  exact (normalized_coordinates w i hi zi hzi).trans
    ((evalAway_ι_equal w i j (by simpa [evaluate] using hi)
      (by simpa [evaluate] using hj)).trans (normalized_coordinates w j hj zj hzj).symm)

end CoordinateTransitions

section CoordinateOpens

variable {D : Type (max u v)} [CommRing D] [Algebra k D]

private theorem coordinates_preimage (i : σ) (w : σ → D) (wi : w i = 1)
    (n : ℕ) (hn : 0 < n) (p : MvPolynomial σ k) (hp : p ∈ grading k σ n) :
    coordinates (k := k) i w ⁻¹ᵁ Proj.basicOpen (grading k σ) p =
      PrimeSpectrum.basicOpen (MvPolynomial.aeval (R := k) w p) := by
  let A := grading k σ
  let q := MvPolynomial.X (R := k) i
  have hq : q ∈ A 1 := isHomogeneous_X k i
  let m := Spec.map (CommRingCat.ofHom (coordRing (k := k) i w))
  have e : (Proj.awayι A q hq Nat.one_pos) ⁻¹ᵁ Proj.basicOpen A p =
      PrimeSpectrum.basicOpen (Away.isLocalizationElem hq hp) :=
    Proj.awayι_preimage_basicOpen A hq Nat.one_pos hp hn
  have ef : coordRing (k := k) i w (Away.isLocalizationElem hq hp) =
      MvPolynomial.aeval (R := k) w p := by
    unfold Away.isLocalizationElem
    rw [coordRing_homogeneous (k := k) i w wi]
    simp
  ext x
  change (Proj.awayι A q hq Nat.one_pos) (m x) ∈ Proj.basicOpen A p ↔ _
  change m x ∈ (Proj.awayι A q hq Nat.one_pos) ⁻¹ᵁ Proj.basicOpen A p ↔ _
  rw [e]
  change _ ∉ (PrimeSpectrum.comap (coordRing (k := k) i w) x).asIdeal ↔
    MvPolynomial.aeval (R := k) w p ∉ x.asIdeal
  change coordRing (k := k) i w (Away.isLocalizationElem hq hp) ∉ x.asIdeal ↔ _
  rw [ef]

private theorem coordinates_preimage_var (i j : σ) (w : σ → D) (wi : w i = 1) :
    coordinates (k := k) i w ⁻¹ᵁ Proj.basicOpen (grading k σ) (MvPolynomial.X j) =
      PrimeSpectrum.basicOpen (w j) := by
  exact (coordinates_preimage i w wi 1 Nat.one_pos _ (isHomogeneous_X k j)).trans
    (congrArg PrimeSpectrum.basicOpen (MvPolynomial.aeval_X w j))

private theorem coordinates_closed (i : σ) (w : σ → D)
    (hs : Function.Surjective (MvPolynomial.aeval (R := k)
      (fun j : {j : σ // j ≠ i} ↦ w j.1))) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (coordRing (k := k) i w))) := by
  have hi : Function.Surjective (chartInv (k := k) i) := (leftInverse_chartInv i).surjective
  exact IsClosedImmersion.spec_of_surjective _ (hs.comp hi)

end CoordinateOpens

section ProjectiveBaseGeometry

variable (n : ℕ)

private theorem standardCover_base (i : Fin (n + 1)) :
    (standardCover (k := k) (σ := Fin (n + 1))).f i ≫ projectiveSpaceToBase k n =
      Spec.map (CommRingCat.ofHom (constants i)) := by
  let A := grading k (Fin (n + 1))
  let c : k →+* A 0 := (GradedRing.projZeroRingHom' A).comp MvPolynomial.C
  let e : A 0 →+* Chart (k := k) i :=
    fromZeroRingHom A (Submonoid.powers (MvPolynomial.X i))
  change _ ≫ Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom c) = _
  have hi : ((standardCover (k := k) (σ := Fin (n + 1))).f i) ≫
      Proj.toSpecZero A = Spec.map (CommRingCat.ofHom e) :=
    Proj.awayι_toSpecZero (𝒜 := A) _ (isHomogeneous_X k i) Nat.one_pos
  rw [← Category.assoc, hi]
  exact (spec_comp_ring c e).symm

private theorem projectiveSpace_smooth : Smooth (projectiveSpaceToBase k n) := by
  let U := (standardCover (k := k) (σ := Fin (n + 1))).openCover
  letI : ∀ i : U.I₀, IsAffine (U.X i) := by
    intro i
    let j : Fin (n + 1) := i
    change IsAffine (Spec (.of (Chart (k := k) j)))
    infer_instance
  refine HasRingHomProperty.of_source_openCover (P := @Smooth) (Q := RingHom.Smooth) U ?_
  intro i
  let j : Fin (n + 1) := i
  apply HasRingHomProperty.appTop (P := @Smooth)
  change Smooth ((standardCover (k := k) (σ := Fin (n + 1))).f j ≫ _)
  rw [standardCover_base (k := k) n j]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  change RingHom.Smooth (constants j)
  have h : (chartMap (k := k) j).comp MvPolynomial.C = constants j := by
    apply RingHom.ext
    intro a
    exact MvPolynomial.eval₂Hom_C _ _ _
  rw [← h]
  have hC : RingHom.Smooth (MvPolynomial.C : k →+* MvPolynomial {l // l ≠ j} k) := by
    change RingHom.Smooth (algebraMap k (MvPolynomial {l // l ≠ j} k))
    exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  exact hC.comp (RingHom.Smooth.of_bijective (equivalence (k := k) j).bijective)

private def projGenericPoint : projectiveSpace k n where
  asHomogeneousIdeal := ⊥
  isPrime := by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance
  not_irrelevant_le := by
    intro h
    have e := HomogeneousIdeal.mem_irrelevant_of_mem (grading k (Fin (n + 1)))
      Nat.one_pos (isHomogeneous_X k (0 : Fin (n + 1)))
    exact MvPolynomial.X_ne_zero _ (Ideal.mem_bot.mp (h e))

private theorem projGenericPoint_dense :
    closure ({projGenericPoint (k := k) n} : Set (projectiveSpace k n)) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  apply (ProjectiveSpectrum.le_iff_mem_closure _ _ _).mp
  exact (ProjectiveSpectrum.as_ideal_le_as_ideal _ _ _).mp bot_le

private theorem projectiveSpace_integral : IsIntegral (projectiveSpace k n) := by
  let U := (standardCover (k := k) (σ := Fin (n + 1))).openCover
  letI : ∀ i : U.I₀, IsReduced (U.X i) := by
    intro i
    let j : Fin (n + 1) := i
    change IsReduced (Spec (.of (Chart (k := k) j)))
    letI : IsDomain (Chart (k := k) j) := (equivalence (k := k) j).symm.toMulEquiv.isDomain _
    infer_instance
  letI : IsReduced (projectiveSpace k n) := IsReduced.of_openCover _ U
  have h := (isIrreducible_singleton (x := projGenericPoint (k := k) n)).closure
  rw [projGenericPoint_dense (k := k) n] at h
  letI : IrreducibleSpace (projectiveSpace k n) := (irreducibleSpace_def _).mpr h
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end ProjectiveBaseGeometry

end
end OMA.ProjectiveChart

namespace OMA.ClosureCharts

noncomputable section

variable {G X V Z : Scheme.{u}} (g : G ⟶ Z) (h : G ⟶ X) (p : X ⟶ V) (i : V ⟶ Z)
variable [IsSchemeTheoreticallyDominant h] [IsClosedImmersion p] [IsOpenImmersion i]

private theorem equalKernels (e : h ≫ p ≫ i = g) : (p ≫ i).ker = g.ker := by
  rw [← e, Scheme.Hom.ker_comp h (p ≫ i), h.ker_eq_bot]
  exact (Scheme.IdealSheafData.map_bot (p ≫ i)).symm

private def chart (e : h ≫ p ≫ i = g) : X ⟶ g.image :=
  (p ≫ i).toImage ≫ eqToHom (congrArg Scheme.IdealSheafData.subscheme (equalKernels g h p i e))

private theorem chart_open [QuasiCompact (p ≫ i)] (e : h ≫ p ≫ i = g) :
    IsOpenImmersion (chart g h p i e) := by
  unfold chart
  infer_instance

private theorem subscheme_eqToHom_comp {I J : Z.IdealSheafData} (E : I = J) :
    eqToHom (congrArg Scheme.IdealSheafData.subscheme E) ≫ J.subschemeι = I.subschemeι := by
  subst J
  simp

private theorem chart_comp (e : h ≫ p ≫ i = g) :
    chart g h p i e ≫ g.imageι = p ≫ i := by
  unfold chart Scheme.Hom.imageι
  rw [Category.assoc, subscheme_eqToHom_comp (equalKernels g h p i e)]
  exact (p ≫ i).toImage_imageι

private theorem chart_closure [QuasiCompact g] [QuasiCompact (p ≫ i)]
    (e : h ≫ p ≫ i = g) (z : V) (hz : i z ∈ Set.range g.imageι) :
    z ∈ Set.range p := by
  have he : Set.range (⇑g.imageι) = closure (Set.range (⇑(p ≫ i))) := by
    change Set.range (⇑g.ker.subschemeι) = _
    rw [g.ker.range_subschemeι, ← equalKernels g h p i e, (p ≫ i).support_ker]
  change i z ∈ Set.range (⇑g.imageι) at hz
  rw [he] at hz
  have he' : Set.range (⇑(p ≫ i)) = i '' Set.range (⇑p) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  rw [he'] at hz
  have hz' : z ∈ closure (Set.range (⇑p)) := by
    rw [i.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image]
    exact hz
  simpa only [p.isClosedEmbedding.isClosed_range.closure_eq] using hz'


private theorem chart_range [QuasiCompact g] [QuasiCompact (p ≫ i)]
    (e : h ≫ p ≫ i = g) (z : g.image) :
    z ∈ Set.range (chart g h p i e) ↔ g.imageι z ∈ Set.range i := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨p a, by
      simpa only [Scheme.Hom.comp_apply] using
        (congrArg (fun m : X ⟶ Z ↦ m a) (chart_comp g h p i e)).symm⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := chart_closure g h p i e b ⟨z, hb.symm⟩
    refine ⟨a, g.imageι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, chart_comp, Scheme.Hom.comp_apply, ha]
    exact hb

private theorem dominantSpecMap {R S : Type u} [CommRing R] [CommRing S]
    (a : R →+* S) (ha : Function.Injective a) :
    IsDominant (Spec.map (CommRingCat.ofHom a)) := by
  constructor
  change DenseRange (PrimeSpectrum.comap a)
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical a).mpr
  intro r hr
  have h : r = 0 := ha ((RingHom.mem_ker.mp hr).trans (map_zero a).symm)
  rw [h]
  exact Ideal.zero_mem _

private def openCoverOfCharts {ι : Type} {T : Scheme.{u}} (A : ι → Scheme.{u})
    (j : ∀ i, A i ⟶ T) [∀ i, IsOpenImmersion (j i)]
    (C : ∀ z : T, ∃ i, z ∈ Set.range (j i)) : T.OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) ι A j C

private theorem irreducible_of_dominant {T F : Scheme.{u}} [IrreducibleSpace F]
    (d : F ⟶ T) [IsDominant d] : IrreducibleSpace T := by
  have h := (IrreducibleSpace.isIrreducible_univ F).image (⇑d) d.continuous.continuousOn
  rw [Set.image_univ, ← isIrreducible_iff_closure, d.denseRange.closure_range] at h
  exact (irreducibleSpace_def _).mpr h

private theorem glueDominant_compatible {S T Y G : Scheme.{u}}
    (y : Y ⟶ S) [IsSeparated y] (x : T ⟶ S) (𝒰 : T.OpenCover)
    [IsReduced T] (d : G ⟶ T) [IsDominant d]
    (h : ∀ i, G ⟶ 𝒰.X i) (e : ∀ i, h i ≫ 𝒰.f i = d)
    (v : ∀ i, 𝒰.X i ⟶ Y) (vbase : ∀ i, v i ≫ y = 𝒰.f i ≫ x)
    (vd : ∀ i j, h i ≫ v i = h j ≫ v j) (i j : 𝒰.I₀) :
    pullback.fst (𝒰.f i) (𝒰.f j) ≫ v i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ v j := by
  let p := pullback.fst (𝒰.f i) (𝒰.f j)
  let q := pullback.snd (𝒰.f i) (𝒰.f j)
  let l := pullback.lift (h i) (h j) ((e i).trans (e j).symm)
  have hd : l ≫ (p ≫ 𝒰.f i) = d := by
    rw [← Category.assoc, pullback.lift_fst, e]
  haveI : IsDominant (l ≫ (p ≫ 𝒰.f i)) := hd ▸ inferInstanceAs (IsDominant d)
  haveI : IsDominant l := IsDominant.of_comp_of_isOpenImmersion l (p ≫ 𝒰.f i)
  haveI : IsReduced (pullback (𝒰.f i) (𝒰.f j)) :=
    isReduced_of_isOpenImmersion (p ≫ 𝒰.f i)
  have ep : l ≫ p = h i := pullback.lift_fst _ _ _
  have eq : l ≫ q = h j := pullback.lift_snd _ _ _
  apply ext_of_isDominant_of_isSeparated y _ l
  · change l ≫ (p ≫ v i) = l ≫ (q ≫ v j)
    rw [← Category.assoc, ← Category.assoc, ep, eq]
    exact vd i j
  · change (p ≫ v i) ≫ y = (q ≫ v j) ≫ y
    simp only [Category.assoc, vbase]
    exact pullback.condition_assoc _

end
end OMA.ClosureCharts


namespace OMA.IncidenceCover

variable {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]

private theorem third_mem_of_Fermat {a b c : R} (ha : a ∈ P) (hb : b ∈ P)
    (hc : a ^ 3 + b ^ 3 + c ^ 3 ∈ P) : c ∈ P := by
  have ha' : a ^ 3 ∈ P := P.pow_mem_of_mem ha 3 (by decide)
  have hb' : b ^ 3 ∈ P := P.pow_mem_of_mem hb 3 (by decide)
  have h := P.sub_mem hc (P.add_mem ha' hb')
  rw [add_sub_cancel_left] at h
  exact Ideal.IsPrime.mem_of_pow_mem inferInstance 3 h

theorem all_mem_of_four {ta tb tc ua ub uc va vb vc : R}
    (hT : ta ^ 3 + tb ^ 3 + tc ^ 3 ∈ P)
    (hU : ua ^ 3 + ub ^ 3 + uc ^ 3 ∈ P)
    (hV : va ^ 3 + vb ^ 3 + vc ^ 3 ∈ P)
    (hQ : ub ^ 2 - ua * vb ∈ P) (hE : ub - va ∈ P)
    (hta : ta ∈ P) (htb : tb ∈ P) (hua : ua ∈ P) (hvb : vb ∈ P) :
    tc ∈ P ∧ ub ∈ P ∧ uc ∈ P ∧ va ∈ P ∧ vc ∈ P := by
  have hmul : ua * vb ∈ P := Ideal.mul_mem_right _ _ hua
  have hub2 : ub ^ 2 ∈ P := by simpa only [sub_add_cancel] using P.add_mem hQ hmul
  have hub : ub ∈ P := Ideal.IsPrime.mem_of_pow_mem inferInstance 2 hub2
  have hva : va ∈ P := by simpa only [sub_sub_cancel] using P.sub_mem hub hE
  exact ⟨third_mem_of_Fermat P hta htb hT, hub, third_mem_of_Fermat P hua hub hU,
    hva, third_mem_of_Fermat P hva hvb hV⟩

end OMA.IncidenceCover

namespace OMA.AffineSections

noncomputable section

def pull {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : Spec (.of R) ⟶ X) (U : X.Opens) (h : ⊤ ≤ g ⁻¹ᵁ U) : Γ(X, U) →+* R :=
  (Scheme.ΓSpecIso (.of R)).hom.hom.comp (g.appLE U ⊤ h).hom

theorem pull_res {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : Spec (.of R) ⟶ X) {U V : X.Opens} (e : V ≤ U) (h : ⊤ ≤ g ⁻¹ᵁ V)
    (a : Γ(X, U)) :
    pull g V h (X.presheaf.map (homOfLE e).op a) =
      pull g U (h.trans (g.preimage_mono e)) a := by
  have H : X.presheaf.map (homOfLE e).op ≫ g.appLE V ⊤ h =
      g.appLE U ⊤ (h.trans (g.preimage_mono e)) := by
    unfold Scheme.Hom.appLE
    rw [← Category.assoc, g.naturality, Category.assoc, ← Functor.map_comp]
    rfl
  exact congrArg ((Scheme.ΓSpecIso (.of R)).hom.hom)
    (congrArg (fun m : Γ(X, U) ⟶ Γ(Spec (.of R), ⊤) ↦ m a) H)

theorem pull_comp {R S : Type u} [CommRing R] [CommRing S] {X : Scheme.{u}}
    (a : R →+* S) (g : Spec (.of R) ⟶ X) (U : X.Opens) (h : ⊤ ≤ g ⁻¹ᵁ U)
    (h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom a) ≫ g) ⁻¹ᵁ U) (s : Γ(X, U)) :
    pull (Spec.map (CommRingCat.ofHom a) ≫ g) U h' s = a (pull g U h s) := by
  let j := Spec.map (CommRingCat.ofHom a)
  have H : j.appLE ⊤ ⊤ (by simp) = j.appTop := by
    simp [Scheme.Hom.appTop, Scheme.Hom.appLE] <;> exact Category.comp_id _
  change ((j ≫ g).appLE U ⊤ h' ≫ (Scheme.ΓSpecIso (.of S)).hom) s =
    ((g.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ CommRingCat.ofHom a) s
  rw [← Scheme.Hom.appLE_comp_appLE j g U ⊤ ⊤ h (by simp), H, Category.assoc,
    Scheme.ΓSpecIso_naturality, Category.assoc]

def chartIso {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : Spec (.of R) ⟶ X) [IsOpenImmersion g] : Γ(X, g.opensRange) ≃+* R := by
  let e := (IsOpenImmersion.ΓIsoTop g).symm ≪≫ Scheme.ΓSpecIso (.of R)
  exact RingEquiv.ofRingHom e.hom.hom e.inv.hom
    (CommRingCat.hom_ext_iff.mp e.inv_hom_id) (CommRingCat.hom_ext_iff.mp e.hom_inv_id)


theorem pull_morphism_comp {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (g : Spec (.of R) ⟶ X) (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (h : ⊤ ≤ g ⁻¹ᵁ V) (e : V ≤ f ⁻¹ᵁ U) (a : Γ(Y, U)) :
    pull g V h (f.appLE U V e a) =
      pull (g ≫ f) U (h.trans (g.preimage_mono e)) a := by
  change ((f.appLE U V e ≫ g.appLE V ⊤ h) ≫ (Scheme.ΓSpecIso (.of R)).hom) a = _
  rw [Scheme.Hom.appLE_comp_appLE]
  rfl

theorem pull_range {R : Type u} [CommRing R] {X : Scheme.{u}} (g : Spec (.of R) ⟶ X) [IsOpenImmersion g] :
    ⊤ ≤ g ⁻¹ᵁ g.opensRange := fun z _ ↦ ⟨z, rfl⟩

theorem chartIso_eq_pull {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : Spec (.of R) ⟶ X) [IsOpenImmersion g] (a : Γ(X, g.opensRange)) :
    chartIso g a = pull g g.opensRange (pull_range g) a := by
  have eq : ((IsOpenImmersion.ΓIsoTop g).symm).hom = g.appLE g.opensRange ⊤ (pull_range g) := by
    unfold IsOpenImmersion.ΓIsoTop
    change X.presheaf.map (eqToHom g.image_top_eq_opensRange).op ≫
      (g.appIso ⊤).hom = _
    rw [Scheme.Hom.appIso_hom]
    unfold Scheme.Hom.appLE
    rw [← Category.assoc, g.naturality, Category.assoc, ← Functor.map_comp]
    rfl
  change (((IsOpenImmersion.ΓIsoTop g).symm).hom ≫ (Scheme.ΓSpecIso (.of R)).hom) a = _
  rw [eq]
  rfl

def chartIsoAt {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : Spec (.of R) ⟶ X) [IsOpenImmersion g] (U : X.Opens) (e : U = g.opensRange) :
    Γ(X, U) ≃+* R := e ▸ chartIso g

theorem chartIsoAt_eq_pull {R : Type u} [CommRing R] {X : Scheme.{u}}
    (g : Spec (.of R) ⟶ X) [IsOpenImmersion g] (U : X.Opens) (e : U = g.opensRange)
    (h : ⊤ ≤ g ⁻¹ᵁ U) (a : Γ(X, U)) :
    chartIsoAt g U e a = pull g U h a := by
  subst U
  exact chartIso_eq_pull g a

theorem pull_inf {R : Type u} [CommRing R] {X : Scheme.{u}} (g : Spec (.of R) ⟶ X)
    {U V : X.Opens} (hU : ⊤ ≤ g ⁻¹ᵁ U) (hV : ⊤ ≤ g ⁻¹ᵁ V) : ⊤ ≤ g ⁻¹ᵁ (U ⊓ V) :=
  fun z hz ↦ ⟨hU hz, hV hz⟩

end
end OMA.AffineSections

namespace OMA.Projectivity

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_370264
open scoped AlgebraicGeometry

private theorem absoluteProjectivity {k : Type u} [Field k] {X : Scheme.{u}}
    (x : X ⟶ Spec (CommRingCat.of k)) (n : ℕ) (j : X ⟶ projectiveSpace k n)
    [IsClosedImmersion j] (hj : j ≫ projectiveSpaceToBase k n = x) :
    projectiveOver x (𝟙 _) := by
  let w : x ≫ 𝟙 _ = j ≫ projectiveSpaceToBase k n := by rw [hj, Category.comp_id]
  let l := pullback.lift x j w
  have hl : l ≫ pullback.snd (𝟙 _) (projectiveSpaceToBase k n) = j := pullback.lift_snd _ _ w
  haveI : IsClosedImmersion (l ≫ pullback.snd (𝟙 _) (projectiveSpaceToBase k n)) := by
    rw [hl]
    infer_instance
  exact ⟨n, l, IsClosedImmersion.of_comp l (pullback.snd (𝟙 _) (projectiveSpaceToBase k n)),
    pullback.lift_fst _ _ w⟩

private theorem relativeProjectivity {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (y : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated y]
    (n : ℕ) (j : X ⟶ projectiveSpace k n) [IsClosedImmersion j]
    (hj : f ≫ y = j ≫ projectiveSpaceToBase k n) : projectiveOver f y := by
  let l := pullback.lift f j hj
  have hl : l ≫ pullback.snd y (projectiveSpaceToBase k n) = j := pullback.lift_snd _ _ hj
  haveI : IsClosedImmersion (l ≫ pullback.snd y (projectiveSpaceToBase k n)) := by
    rw [hl]
    infer_instance
  exact ⟨n, l, IsClosedImmersion.of_comp l (pullback.snd y (projectiveSpaceToBase k n)),
    pullback.lift_fst _ _ hj⟩

private theorem projectiveSpaceOverBase (k : Type u) [Field k] (n : ℕ) :
    projectiveOver (projectiveSpaceToBase k n) (𝟙 _) := by
  exact absoluteProjectivity _ n (𝟙 _) (Category.id_comp _)

private theorem projectiveSpaceBaseSeparated (k : Type u) [Field k] (n : ℕ) :
    IsSeparated (projectiveSpaceToBase k n) := by
  unfold projectiveSpaceToBase
  infer_instance

end OMA.Projectivity

namespace OMA.Test

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open scoped AlgebraicGeometry

noncomputable section

open OMA.S_mo_370264 OMA.CubicTest

private structure FermatCharts (k : Type u) [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y) where
  U : Y.Opens
  p : Y
  mem_U : p ∈ U
  L : X.Opens
  R : X.Opens
  cover : L ⊔ R = f ⁻¹ᵁ U
  a : Γ(Y, U)
  a_ne_zero : a ≠ 0
  leftSections : Γ(X, L) ≃+* (A k)[X]
  rightSections : Γ(X, R) ≃+* (A k)[X]
  overlapSections : Γ(X, L ⊓ R) ≃+* (B k)[X]
  resLeft : ∀ r : Γ(X, L),
    overlapSections (restrictSection (structureModule X) inf_le_left r) = affineLeft k (leftSections r)
  resRight : ∀ s : Γ(X, R),
    overlapSections (restrictSection (structureModule X) inf_le_right s) = affineRight k (rightSections s)
  resBase : overlapSections (X.presheaf.map (homOfLE (show L ⊓ R ≤ f ⁻¹ᵁ U from
    inf_le_left.trans (le_sup_left.trans cover.le))).op (f.app U a)) = Polynomial.X
  leftFiber : ∀ (W : Y.Opens), p ∈ W → Γ(X, L ⊓ f ⁻¹ᵁ W) →+* A k
  rightFiber : ∀ (W : Y.Opens), p ∈ W → Γ(X, R ⊓ f ⁻¹ᵁ W) →+* A k
  overlapFiber : ∀ (W : Y.Opens), p ∈ W → Γ(X, (L ⊓ R) ⊓ f ⁻¹ᵁ W) →+* B k
  fiberLeft : ∀ (W : Y.Opens) (h : p ∈ W) (r : Γ(X, L ⊓ f ⁻¹ᵁ W)),
    overlapFiber W h (restrictSection (structureModule X)
      (show (L ⊓ R) ⊓ f ⁻¹ᵁ W ≤ L ⊓ f ⁻¹ᵁ W from inf_le_inf_right _ inf_le_left) r) =
      firstChart k (leftFiber W h r)
  fiberRight : ∀ (W : Y.Opens) (h : p ∈ W) (s : Γ(X, R ⊓ f ⁻¹ᵁ W)),
    overlapFiber W h (restrictSection (structureModule X)
      (show (L ⊓ R) ⊓ f ⁻¹ᵁ W ≤ R ⊓ f ⁻¹ᵁ W from inf_le_inf_right _ inf_le_right) s) =
      secondChart k (rightFiber W h s)
  fiberOverlap : ∀ (W : Y.Opens) (h : p ∈ W) (v : Γ(X, L ⊓ R)),
    overlapFiber W h (restrictSection (structureModule X) inf_le_left v) =
      (overlapSections v).eval 0

private def FermatCharts.toCechTorsion {k : Type u} [Field k] {X Y : Scheme.{u}}
    {f : X ⟶ Y} (D : FermatCharts k f) : CechTorsion f where
  U := D.U
  p := D.p
  mem_U := D.mem_U
  A := D.L
  B := D.R
  cover := D.cover
  a := D.a
  a_ne_zero := D.a_ne_zero
  c := D.overlapSections.symm (C (cocycle k))
  killed := by
    refine ⟨0, D.rightSections.symm (-rightPrimitive k), ?_⟩
    let l : Γ(X, D.L ⊓ D.R) := restrictSection (structureModule X) inf_le_left 0
    have hl : l = 0 := by
      change restrictSection (structureModule X) (inf_le_left : D.L ⊓ D.R ≤ D.L)
        0 = (0 : Γ(structureModule X, D.L ⊓ D.R))
      exact map_zero _
    let r : Γ(X, D.L ⊓ D.R) := restrictSection (structureModule X) inf_le_right
      (D.rightSections.symm (-rightPrimitive k))
    apply D.overlapSections.injective
    change D.overlapSections (_ * D.overlapSections.symm (C (cocycle k))) =
      D.overlapSections (l - r)
    rw [map_mul, map_sub, D.resBase, D.overlapSections.apply_symm_apply]
    calc
      _ = affineLeft k 0 - affineRight k (-rightPrimitive k) := affineCocycle_killed k
      _ = D.overlapSections l - D.overlapSections r := by
        congr 1
        · rw [hl, map_zero, map_zero]
        · simpa only [RingEquiv.apply_symm_apply] using
            (D.resRight (D.rightSections.symm (-rightPrimitive k))).symm
  survives := by
    intro W _ h r s he
    let l' : Γ(X, (D.L ⊓ D.R) ⊓ f ⁻¹ᵁ W) := restrictSection (structureModule X)
      (inf_le_inf_right _ inf_le_left) r
    let r' : Γ(X, (D.L ⊓ D.R) ⊓ f ⁻¹ᵁ W) := restrictSection (structureModule X)
      (inf_le_inf_right _ inf_le_right) s
    have hh := congrArg (D.overlapFiber W h) he
    change D.overlapFiber W h (l' - r') = _ at hh
    rw [map_sub] at hh
    apply cocycle_not_boundary k (D.leftFiber W h r) (D.rightFiber W h s)
    calc
      _ = D.overlapFiber W h l' - D.overlapFiber W h r' :=
        congrArg₂ (· - ·) (D.fiberLeft W h r).symm (D.fiberRight W h s).symm
      _ = _ := hh
      _ = cocycle k := by
        simpa only [RingEquiv.apply_symm_apply, eval_C] using
          D.fiberOverlap W h (D.overlapSections.symm (C (cocycle k)))


open OMA.AffineSections OMA.ProjectiveChart

private theorem top_le_preimage_of_constant {R : Type u} [CommRing R] {Z Y : Scheme.{u}}
    (a : Spec (.of R) ⟶ Z) (f : Z ⟶ Y) (p : Y) (h : ∀ z, f (a z) = p)
    (W : Y.Opens) (hp : p ∈ W) :
    ⊤ ≤ a ⁻¹ᵁ (f ⁻¹ᵁ W) := fun z _ ↦ by
  change f (a z) ∈ W
  rwa [h]

private theorem pull_under_restriction {R S : Type u} [CommRing R] [CommRing S]
    {X : Scheme.{u}} (a : R →+* S) (g : Spec (.of R) ⟶ X)
    (V U : X.Opens) (e : V ≤ U) (h : ⊤ ≤ g ⁻¹ᵁ U)
    (h' : ⊤ ≤ (Spec.map (CommRingCat.ofHom a) ≫ g) ⁻¹ᵁ V) (v : Γ(X, U)) :
    pull (Spec.map (CommRingCat.ofHom a) ≫ g) V h'
      (restrictSection (structureModule X) e v) = a (pull g U h v) := by
  exact (pull_res _ e h' v).trans (pull_comp a g U h _ v)

private theorem pull_congr {D : Type u} [CommRing D] {Z : Scheme.{u}}
    {g g' : Spec (.of D) ⟶ Z} (e : g = g') (U : Z.Opens)
    (h : ⊤ ≤ g ⁻¹ᵁ U) (h' : ⊤ ≤ g' ⁻¹ᵁ U) (a : Γ(Z, U)) :
    pull g U h a = pull g' U h' a := by
  subst g'
  rfl

private theorem affineLeft_eval_zero {k : Type u} [Field k] :
    (Polynomial.evalRingHom (0 : B k)).comp (affineLeft k) =
      (firstChart k).comp (Polynomial.evalRingHom (0 : A k)) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [affineLeft]
  · simp [affineLeft]

private theorem affineRight_eval_zero {k : Type u} [Field k] :
    (Polynomial.evalRingHom (0 : B k)).comp (affineRight k) =
      (secondChart k).comp (Polynomial.evalRingHom (0 : A k)) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [affineRight]
  · simp [affineRight]

private def fermatChartsFromMorphisms {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y)
    (l r : Spec (.of (A k)[X]) ⟶ X)
    (m : Spec (.of (B k)[X]) ⟶ X)
    [IsOpenImmersion l] [IsOpenImmersion r] [IsOpenImmersion m]
    (hl : Spec.map (CommRingCat.ofHom (affineLeft k)) ≫ l = m)
    (hr : Spec.map (CommRingCat.ofHom (affineRight k)) ≫ r = m)
    (hm : l.opensRange ⊓ r.opensRange = m.opensRange)
    (U : Y.Opens) (hU : l.opensRange ⊔ r.opensRange = f ⁻¹ᵁ U)
    (a : Γ(Y, U)) (ha : a ≠ 0)
    (hb : pull (m ≫ f) U (by
      rw [Scheme.Hom.comp_preimage, ← hU]
      exact (pull_range m).trans (m.preimage_mono (hm.ge.trans inf_le_left |>.trans le_sup_left))) a =
        (Polynomial.X : (B k)[X]))
    (p : Y) (hp : p ∈ U)
    (h0 : ∀ z : Spec (.of (B k)), f (m (Spec.map (CommRingCat.ofHom
      (Polynomial.evalRingHom (0 : B k))) z)) = p)
    (h1 : ∀ z : Spec (.of (A k)), f (l (Spec.map (CommRingCat.ofHom
      (Polynomial.evalRingHom (0 : A k))) z)) = p)
    (h2 : ∀ z : Spec (.of (A k)), f (r (Spec.map (CommRingCat.ofHom
      (Polynomial.evalRingHom (0 : A k))) z)) = p) :
    FermatCharts k f := by
  let L := l.opensRange
  let R := r.opensRange
  let M := L ⊓ R
  let l₀ := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : A k))) ≫ l
  let r₀ := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : A k))) ≫ r
  let m₀ := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : B k))) ≫ m
  have hL : ⊤ ≤ l₀ ⁻¹ᵁ L := fun z _ ↦ ⟨_, rfl⟩
  have hR : ⊤ ≤ r₀ ⁻¹ᵁ R := fun z _ ↦ ⟨_, rfl⟩
  have hM' : ⊤ ≤ m ⁻¹ᵁ M := by
    change ⊤ ≤ m ⁻¹ᵁ (L ⊓ R)
    rw [hm]
    exact pull_range m
  have hM : ⊤ ≤ m₀ ⁻¹ᵁ M := by
    change ⊤ ≤ m₀ ⁻¹ᵁ (L ⊓ R)
    rw [hm]
    exact fun z _ ↦ ⟨_, rfl⟩
  have eL : Spec.map (CommRingCat.ofHom (firstChart k)) ≫ l₀ = m₀ := by
    unfold l₀ m₀
    rw [← Category.assoc, ← spec_comp_ring, ← hl, ← Category.assoc, ← spec_comp_ring,
      affineLeft_eval_zero]
  have eR : Spec.map (CommRingCat.ofHom (secondChart k)) ≫ r₀ = m₀ := by
    unfold r₀ m₀
    rw [← Category.assoc, ← spec_comp_ring, ← hr, ← Category.assoc, ← spec_comp_ring,
      affineRight_eval_zero]
  refine
    { U := U
      p := p
      mem_U := hp
      L := L
      R := R
      cover := hU
      a := a
      a_ne_zero := ha
      leftSections := chartIso l
      rightSections := chartIso r
      overlapSections := chartIsoAt m M hm
      resLeft := ?_
      resRight := ?_
      resBase := ?_
      leftFiber := fun W h ↦ pull l₀ _ (pull_inf l₀ hL
        (top_le_preimage_of_constant l₀ f p (by simpa only [l₀, Scheme.Hom.comp_apply] using h1) W h))
      rightFiber := fun W h ↦ pull r₀ _ (pull_inf r₀ hR
        (top_le_preimage_of_constant r₀ f p (by simpa only [r₀, Scheme.Hom.comp_apply] using h2) W h))
      overlapFiber := fun W h ↦ pull m₀ _ (pull_inf m₀ hM
        (top_le_preimage_of_constant m₀ f p (by simpa only [m₀, Scheme.Hom.comp_apply] using h0) W h))
      fiberLeft := ?_
      fiberRight := ?_
      fiberOverlap := ?_ }
  · intro v
    let v' := restrictSection (structureModule X) (show M ≤ L from inf_le_left) v
    change chartIsoAt m M hm v' = affineLeft k (chartIso l v)
    calc
      _ = pull m M hM' v' := chartIsoAt_eq_pull m M hm hM' v'
      _ = _ := pull_congr hl.symm M hM' (by rw [hl]; exact hM') v'
      _ = _ := pull_under_restriction (affineLeft k) l M L inf_le_left _ _ v
      _ = _ := congrArg (affineLeft k) (chartIso_eq_pull l v).symm
  · intro v
    let v' := restrictSection (structureModule X) (show M ≤ R from inf_le_right) v
    change chartIsoAt m M hm v' = affineRight k (chartIso r v)
    calc
      _ = pull m M hM' v' := chartIsoAt_eq_pull m M hm hM' v'
      _ = _ := pull_congr hr.symm M hM' (by rw [hr]; exact hM') v'
      _ = _ := pull_under_restriction (affineRight k) r M R inf_le_right _ _ v
      _ = _ := congrArg (affineRight k) (chartIso_eq_pull r v).symm
  · let e : M ≤ f ⁻¹ᵁ U := inf_le_left.trans (le_sup_left.trans hU.le)
    change chartIsoAt m M hm (f.appLE U M e a) = _
    exact (chartIsoAt_eq_pull m M hm hM' _).trans
      ((pull_morphism_comp m f U M hM' e a).trans hb)
  · intro W h v
    refine (pull_congr eL.symm _ _ (by
      rw [eL]
      exact pull_inf m₀ hM (top_le_preimage_of_constant m₀ f p h0 W h)) _).trans ?_
    exact pull_under_restriction (firstChart k) l₀ (M ⊓ f ⁻¹ᵁ W) (L ⊓ f ⁻¹ᵁ W)
      (inf_le_inf_right _ inf_le_left) _ _ v
  · intro W h v
    refine (pull_congr eR.symm _ _ (by
      rw [eR]
      exact pull_inf m₀ hM (top_le_preimage_of_constant m₀ f p h0 W h)) _).trans ?_
    exact pull_under_restriction (secondChart k) r₀ (M ⊓ f ⁻¹ᵁ W) (R ⊓ f ⁻¹ᵁ W)
      (inf_le_inf_right _ inf_le_right) _ _ v
  · intro W h v
    exact (pull_under_restriction (Polynomial.evalRingHom (0 : B k)) m
      (M ⊓ f ⁻¹ᵁ W) M inf_le_left hM' _ v).trans
      (congrArg (Polynomial.evalRingHom (0 : B k)) (chartIsoAt_eq_pull m M hm hM' v).symm)

end
end OMA.Test


namespace OMA.ProjectiveProper

open OMA.S_mo_370264

noncomputable section

variable (k : Type u) [Field k] (n : ℕ)

private abbrev grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

noncomputable local instance : GradedAlgebra (grading k n) := MvPolynomial.gradedAlgebra

private theorem scalarToZero_surjective : Function.Surjective
    ((GradedRing.projZeroRingHom' (grading k n)).comp MvPolynomial.C) := by
  intro a
  have ha : (a : MvPolynomial (Fin (n + 1)) k).IsHomogeneous 0 := a.property
  have he : (a : MvPolynomial (Fin (n + 1)) k) =
      MvPolynomial.C (MvPolynomial.constantCoeff (a : MvPolynomial (Fin (n + 1)) k)) := by
    rwa [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at ha
  refine ⟨MvPolynomial.constantCoeff (a : MvPolynomial (Fin (n + 1)) k), ?_⟩
  apply Subtype.ext
  rw [RingHom.comp_apply, ← he]
  exact DirectSum.decompose_of_mem_same _ a.property

private theorem projectiveSpace_proper : IsProper (projectiveSpaceToBase k n) := by
  classical
  let 𝒜 := grading k n
  let c : k →+* 𝒜 0 := (GradedRing.projZeroRingHom' 𝒜).comp MvPolynomial.C
  have hc' (a : k) : ((c a : 𝒜 0) : MvPolynomial (Fin (n + 1)) k) =
      MvPolynomial.C a := DirectSum.decompose_of_mem_same _ (MvPolynomial.isHomogeneous_C _ a)
  have hc₀ : Function.Injective c := fun a b hab ↦
    MvPolynomial.C_injective _ _ (by simpa only [hc'] using congrArg Subtype.val hab)
  letI : Nontrivial (𝒜 0) := Function.Injective.nontrivial hc₀
  let P := MvPolynomial (Fin (n + 1)) k
  let generators : Finset P := Finset.univ.image MvPolynomial.X
  letI : Algebra.FiniteType (𝒜 0) P := by
    refine ⟨⟨generators, top_unique ?_⟩⟩
    intro p hp
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [← hc' a]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq =>
      exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      apply Subalgebra.mul_mem _ hp
      apply Algebra.subset_adjoin
      change MvPolynomial.X i ∈ Finset.univ.image (MvPolynomial.X : Fin (n + 1) → P)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hc : Function.Bijective c := ⟨hc₀, scalarToZero_surjective k n⟩
  let e := RingEquiv.ofBijective c hc
  letI : IsIso (CommRingCat.ofHom c) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  change IsProper (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom c))
  with_unfolding_all infer_instance

private theorem dominant_over_proper_isSurjective {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (y : Y ⟶ S) [IsDominant f] [IsSeparated y] [IsProper (f ≫ y)] :
    Surjective f := by
  letI : IsProper f := IsProper.of_comp f y
  exact surjective_of_isDominant_of_isClosed_range f (f.isClosedMap.isClosed_range)

end
end OMA.ProjectiveProper

namespace OMA.Incidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_370264
open OMA.CubicTest OMA.ProjectiveChart OMA.ClosureCharts
open scoped AlgebraicGeometry
open Polynomial

noncomputable section

variable (k : Type u) [Field k] [CharP k 2]

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
noncomputable local instance {σ : Type} : GradedAlgebra (grading k σ) :=
  MvPolynomial.gradedAlgebra

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private abbrev BranchScheme := Spec (CommRingCat.of (A k)[X])
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private abbrev GenericScheme := Spec (CommRingCat.of (commonField k))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def pivot (i : Fin 4) : Fin 9 := ![0, 3, 1, 7] i
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def basePivot (i : Fin 4) : Fin 3 := ![0, 1, 0, 2] i

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def rows (i : Fin 4) : Fin 9 → (A k)[X] :=
  ![leftT k, leftU k, rightT k, rightV k] i

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def baseRows (i : Fin 4) : Fin 3 → (A k)[X] :=
  ![![1, X, X * C (parameter k)], ![X, 1, C (parameter k)],
    ![1, X * C (parameter k), X], ![X, C (parameter k), 1]] i

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def genericRows : Fin 9 → commonField k :=
  ![1, genericB k, genericC k, genericT k, genericT k * genericB k,
    genericT k * genericC k, genericT k * genericB k,
    genericT k * genericB k * genericB k, genericT k * genericB k * genericC k]

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def genericBaseRows : Fin 3 → commonField k :=
  ![1, genericT k, genericT k * genericB k]

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem rows_pivot (i : Fin 4) : rows k i (pivot i) = 1 := by
  fin_cases i <;> rfl

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem baseRows_pivot (i : Fin 4) : baseRows k i (basePivot i) = 1 := by
  fin_cases i <;> rfl

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem genericRows_pivot (i : Fin 4) : genericRows k (pivot i) ≠ 0 := by
  have ht := genericT_ne_zero k
  have hb := genericB_ne_zero k
  fin_cases i
  · exact one_ne_zero
  · exact ht
  · exact hb
  · exact mul_ne_zero (mul_ne_zero ht hb) hb

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem genericBaseRows_pivot (i : Fin 4) : genericBaseRows k (basePivot i) ≠ 0 := by
  fin_cases i
  · exact one_ne_zero
  · exact genericT_ne_zero k
  · exact one_ne_zero
  · exact mul_ne_zero (genericT_ne_zero k) (genericB_ne_zero k)

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem rows_normalized (i : Fin 4) (j : Fin 9) :
    genericBranch k i (rows k i j) =
      genericRows k j * (genericRows k (pivot i))⁻¹ := by
  have ht := genericT_ne_zero k
  have hb := genericB_ne_zero k
  fin_cases i <;> fin_cases j <;>
    simp [rows, pivot, genericRows, leftT, leftU, rightT, rightV, incidenceCoordinates,
      swappedCoordinates, genericBranch_parameter, genericBranch_root, genericBranch_variable,
      mul_inv_rev, ← mul_assoc] <;> field_simp <;> try ring
  all_goals tauto

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem baseRows_normalized (i : Fin 4) (j : Fin 3) :
    genericBranch k i (baseRows k i j) =
      genericBaseRows k j * (genericBaseRows k (basePivot i))⁻¹ := by
  have ht := genericT_ne_zero k
  have hb := genericB_ne_zero k
  fin_cases i <;> fin_cases j <;>
    simp [baseRows, basePivot, genericBaseRows, genericBranch_parameter, genericBranch_variable,
      mul_inv_rev, ← mul_assoc] <;> field_simp <;> try ring
  all_goals tauto

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def branchGeneric (i : Fin 4) : GenericScheme k ⟶ BranchScheme k :=
  Spec.map (CommRingCat.ofHom (genericBranch k i).toRingHom)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def ambient (i : Fin 4) : BranchScheme k ⟶ projectiveSpace k 8 :=
  coordinates (k := k) (pivot i) (rows k i)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def branchBase (i : Fin 4) : BranchScheme k ⟶ projectiveSpace k 2 :=
  coordinates (k := k) (basePivot i) (baseRows k i)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def genericAmbient : GenericScheme k ⟶ projectiveSpace k 8 :=
  coordinates (k := k) 0 (genericRows k)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def genericBase : GenericScheme k ⟶ projectiveSpace k 2 :=
  coordinates (k := k) 0 (genericBaseRows k)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem branch_comp_ambient (i : Fin 4) :
    branchGeneric k i ≫ ambient k i = genericAmbient k := by
  unfold branchGeneric ambient genericAmbient
  refine (coordinates_comp (k := k) (pivot i) (rows k i) (rows_pivot k i) (genericBranch k i)).trans ?_
  apply coordinates_eq_of_normalized (genericRows k) (pivot i) 0 (genericRows_pivot k i)
    one_ne_zero
  · exact rows_normalized k i
  · intro j
    change _ = _ * (1 : commonField k)⁻¹
    simp

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem branch_comp_base (i : Fin 4) :
    branchGeneric k i ≫ branchBase k i = genericBase k := by
  unfold branchGeneric branchBase genericBase
  refine (coordinates_comp (k := k) (basePivot i) (baseRows k i) (baseRows_pivot k i) (genericBranch k i)).trans ?_
  apply coordinates_eq_of_normalized (genericBaseRows k) (basePivot i) 0
    (genericBaseRows_pivot k i) one_ne_zero
  · exact baseRows_normalized k i
  · intro j
    change _ = _ * (1 : commonField k)⁻¹
    simp

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private abbrev chartClosed (i : Fin 4) :=
  Spec.map (CommRingCat.ofHom (coordRing (k := k) (pivot i) (rows k i)))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private abbrev chartIntoAmbient (i : Fin 4) :=
  (standardCover (k := k) (σ := Fin 9)).f (pivot i)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 120000 in
private local instance chartClosed_closed (i : Fin 4) : IsClosedImmersion (chartClosed k i) := by
  apply coordinates_closed
  fin_cases i
  · exact leftT_surjective k
  · exact leftU_surjective k
  · exact rightT_surjective k
  · exact rightV_surjective k

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private local instance chartIntoAmbient_open (i : Fin 4) : IsOpenImmersion (chartIntoAmbient k i) :=
  (standardCover (k := k) (σ := Fin 9)).map_prop (pivot i)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private local instance branchGeneric_dominant (i : Fin 4) : IsDominant (branchGeneric k i) :=
  dominantSpecMap _ (genericBranch_injective k i)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private local instance branchGeneric_schemeDominant (i : Fin 4) :
    IsSchemeTheoreticallyDominant (branchGeneric k i) :=
  IsSchemeTheoreticallyDominant.of_isDominant _


set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private abbrev incidenceScheme := (genericAmbient k).image

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def incidenceChart (i : Fin 4) : BranchScheme k ⟶ incidenceScheme k :=
  @chart _ _ _ _ (genericAmbient k) (branchGeneric k i) (chartClosed k i)
    (chartIntoAmbient k i) (branchGeneric_schemeDominant k i) (chartClosed_closed k i)
    (chartIntoAmbient_open k i) (branch_comp_ambient k i)


set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem incidenceChart_comp (i : Fin 4) :
    incidenceChart k i ≫ (genericAmbient k).imageι = ambient k i := by
  exact @chart_comp _ _ _ _ (genericAmbient k) (branchGeneric k i) (chartClosed k i)
    (chartIntoAmbient k i) (branchGeneric_schemeDominant k i) (chartClosed_closed k i)
    (chartIntoAmbient_open k i) (branch_comp_ambient k i)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem incidenceChart_open (i : Fin 4) : IsOpenImmersion (incidenceChart k i) := by
  exact @chart_open _ _ _ _ (genericAmbient k) (branchGeneric k i) (chartClosed k i)
    (chartIntoAmbient k i) (branchGeneric_schemeDominant k i) (chartClosed_closed k i)
    (chartIntoAmbient_open k i) (quasiCompact_of_noetherianSpace_source _) (branch_comp_ambient k i)
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2200000 in
private local instance genericAmbient_quasiCompact : QuasiCompact (genericAmbient k) := by
  haveI : Finite (PrimeSpectrum (commonField k)) := Finite.of_subsingleton
  haveI : TopologicalSpace.NoetherianSpace (PrimeSpectrum (commonField k)) :=
    TopologicalSpace.Finite.to_noetherianSpace
  exact @quasiCompact_of_noetherianSpace_source (GenericScheme k) _
    (inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum (commonField k))))
    (genericAmbient k)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem incidenceChart_range (i : Fin 4) (z : incidenceScheme k) :
    z ∈ Set.range (incidenceChart k i) ↔
      (genericAmbient k).imageι z ∈ Proj.basicOpen (grading k (Fin 9)) (MvPolynomial.X (pivot i)) := by
  refine (@chart_range _ _ _ _ (genericAmbient k) (branchGeneric k i) (chartClosed k i)
    (chartIntoAmbient k i) (branchGeneric_schemeDominant k i) (chartClosed_closed k i)
    (chartIntoAmbient_open k i) (genericAmbient_quasiCompact k)
    (quasiCompact_of_noetherianSpace_source _) (branch_comp_ambient k i) z).trans ?_
  rw [← Proj.opensRange_awayι (grading k (Fin 9)) _ (MvPolynomial.isHomogeneous_X k (pivot i)) Nat.one_pos]
  rfl

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem image_mem_of_eval_zero (n : ℕ) (hn : 0 < n)
    (p : MvPolynomial (Fin 9) k) (hp : p ∈ grading k (Fin 9) n)
    (e : MvPolynomial.aeval (R := k) (genericRows k) p = 0) (z : incidenceScheme k) :
    p ∈ ((genericAmbient k).imageι z).asHomogeneousIdeal := by
  let g := genericAmbient k
  have he : g ⁻¹ᵁ Proj.basicOpen (grading k (Fin 9)) p = ⊥ := by
    change coordinates (k := k) 0 (genericRows k) ⁻¹ᵁ _ = _
    exact (coordinates_preimage (0 : Fin 9) (genericRows k) rfl n hn p hp).trans
      (by rw [e]; exact PrimeSpectrum.basicOpen_zero)
  have hs : Set.range (⇑g) ⊆ ProjectiveSpectrum.zeroLocus (grading k (Fin 9)) {p} := by
    rintro _ ⟨a, rfl⟩
    apply (ProjectiveSpectrum.mem_zeroLocus _ _ _).mpr
    intro q hq
    have hpq := Set.mem_singleton_iff.mp hq
    subst q
    by_contra hm
    have h : a ∈ g ⁻¹ᵁ Proj.basicOpen (grading k (Fin 9)) p := hm
    rw [he] at h
    exact h
  have hz : g.imageι z ∈ closure (Set.range (⇑g)) := by
    rw [← g.support_ker, ← g.ker.range_subschemeι]
    exact ⟨z, rfl⟩
  have hz' := closure_minimal hs (ProjectiveSpectrum.isClosed_zeroLocus _ {p}) hz
  exact (ProjectiveSpectrum.mem_zeroLocus _ _ _).mp hz' (Set.mem_singleton p)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private abbrev pv (j : Fin 9) : MvPolynomial (Fin 9) k := MvPolynomial.X j

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem generic_Fermat :
    1 + genericB k ^ 3 + genericC k ^ 3 = 0 := by
  have hb : 1 + fiberRatio k ^ 3 + (root _ : B k) ^ 3 = 0 := by
    rw [root_cube, fiberRatio, ← map_pow, ← map_one (inc _), ← map_add, add_neg_cancel]
  simpa only [map_add, map_pow, map_one, map_zero] using
    congrArg (algebraMap (B k) (commonField k)) hb

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem cubic_mem (a b c : Fin 9) (t : commonField k)
    (ha : genericRows k a = t) (hb : genericRows k b = t * genericB k)
    (hc : genericRows k c = t * genericC k) (z : incidenceScheme k) :
    pv k a ^ 3 + pv k b ^ 3 + pv k c ^ 3 ∈
      ((genericAmbient k).imageι z).asHomogeneousIdeal := by
  have h (i : Fin 9) : pv k i ^ 3 ∈ grading k (Fin 9) 3 :=
    (MvPolynomial.isHomogeneous_X k i).pow 3
  apply image_mem_of_eval_zero k 3 (by decide) _
    ((grading k (Fin 9) 3).add_mem ((grading k (Fin 9) 3).add_mem (h a) (h b)) (h c)) _ z
  simp only [map_add, map_pow, pv, MvPolynomial.aeval_X, ha, hb, hc, mul_pow]
  calc
    _ = t ^ 3 * (1 + genericB k ^ 3 + genericC k ^ 3) := by ring
    _ = _ := by rw [generic_Fermat, mul_zero]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem quadratic_mem (z : incidenceScheme k) :
    pv k 4 ^ 2 - pv k 3 * pv k 7 ∈ ((genericAmbient k).imageι z).asHomogeneousIdeal := by
  have h₁ : pv k 4 ^ 2 ∈ grading k (Fin 9) 2 := (MvPolynomial.isHomogeneous_X k (4 : Fin 9)).pow 2
  have h₂ : pv k 3 * pv k 7 ∈ grading k (Fin 9) 2 :=
    (MvPolynomial.isHomogeneous_X k (3 : Fin 9)).mul (MvPolynomial.isHomogeneous_X k (7 : Fin 9))
  apply image_mem_of_eval_zero k 2 (by decide) _ ((grading k (Fin 9) 2).sub_mem h₁ h₂) _ z
  simp [pv, genericRows] <;> ring

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem linear_mem (z : incidenceScheme k) :
    pv k 4 - pv k 6 ∈ ((genericAmbient k).imageι z).asHomogeneousIdeal := by
  apply image_mem_of_eval_zero k 1 Nat.one_pos _
    ((grading k (Fin 9) 1).sub_mem (MvPolynomial.isHomogeneous_X k _) (MvPolynomial.isHomogeneous_X k _)) _ z
  simp [pv, genericRows]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem incidenceChart_covers (z : incidenceScheme k) :
    ∃ i, z ∈ Set.range (incidenceChart k i) := by
  by_contra! h
  let q := (genericAmbient k).imageι z
  let P := q.asHomogeneousIdeal.toIdeal
  haveI : P.IsPrime := q.isPrime
  have hz (i : Fin 4) : pv k (pivot i) ∈ P := by
    exact not_not.mp (fun hi ↦ h i ((incidenceChart_range k i z).mpr hi))
  have hT := cubic_mem k 0 1 2 1 rfl (one_mul _).symm (one_mul _).symm z
  have hU := cubic_mem k 3 4 5 (genericT k) rfl rfl rfl z
  have hV := cubic_mem k 6 7 8 (genericT k * genericB k) rfl rfl rfl z
  obtain ⟨htc, hub, huc, hva, hvc⟩ := OMA.IncidenceCover.all_mem_of_four P hT hU hV
    (quadratic_mem k z) (linear_mem k z) (hz 0) (hz 2) (hz 1) (hz 3)
  have hall (i : Fin 9) : pv k i ∈ P := by
    fin_cases i
    · exact hz 0
    · exact hz 2
    · exact htc
    · exact hz 1
    · exact hub
    · exact huc
    · exact hva
    · exact hz 3
    · exact hvc
  let V := standardCover (k := k) (σ := Fin 9)
  let a : Fin 9 := V.idx q
  have e : q ∈ Proj.basicOpen (grading k (Fin 9)) (pv k a) := by
    rw [← Proj.opensRange_awayι (grading k (Fin 9)) _ (MvPolynomial.isHomogeneous_X k a) Nat.one_pos]
    exact V.covers q
  exact e (hall a)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def incidenceCover : (incidenceScheme k).OpenCover := by
  letI : ∀ i, IsOpenImmersion (incidenceChart k i) := incidenceChart_open k
  exact openCoverOfCharts (fun _ ↦ BranchScheme k) (incidenceChart k) (incidenceChart_covers k)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem incidence_reduced : IsReduced (incidenceScheme k) := by
  letI : ∀ i : (incidenceCover k).I₀, IsReduced ((incidenceCover k).X i) :=
    fun _ ↦ inferInstanceAs (IsReduced (BranchScheme k))
  exact IsReduced.of_openCover _ (incidenceCover k)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem incidence_integral : IsIntegral (incidenceScheme k) := by
  letI := incidence_reduced k
  letI := irreducible_of_dominant (genericAmbient k).toImage
  exact isIntegral_of_irreducibleSpace_of_isReduced _


set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private abbrev incidenceInclusion : incidenceScheme k ⟶ projectiveSpace k 8 :=
  (genericAmbient k).imageι

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def incidenceStructure : incidenceScheme k ⟶ Spec (.of k) :=
  incidenceInclusion k ≫ projectiveSpaceToBase k 8

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem chart_structure (i : Fin 4) :
    incidenceChart k i ≫ incidenceStructure k = Spec.map (CommRingCat.ofHom
      (algebraMap k (A k)[X])) := by
  unfold incidenceStructure
  rw [← Category.assoc, incidenceChart_comp]
  exact coordinates_base (pivot i) (rows k i)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem branch_base_commutes (i : Fin 4) :
    branchBase k i ≫ projectiveSpaceToBase k 2 = incidenceChart k i ≫ incidenceStructure k :=
  (coordinates_base (basePivot i) (baseRows k i)).trans (chart_structure k i).symm

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem branch_to_image (i : Fin 4) :
    branchGeneric k i ≫ incidenceChart k i = (genericAmbient k).toImage := by
  rw [← cancel_mono (incidenceInclusion k), Category.assoc, incidenceChart_comp,
    branch_comp_ambient, Scheme.Hom.toImage_imageι]

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def incidenceProjection : incidenceScheme k ⟶ projectiveSpace k 2 := by
  letI := OMA.Projectivity.projectiveSpaceBaseSeparated k 2
  letI := incidence_reduced k
  exact (incidenceCover k).glueMorphisms (branchBase k)
    (glueDominant_compatible (projectiveSpaceToBase k 2) (incidenceStructure k)
      (incidenceCover k) (genericAmbient k).toImage (branchGeneric k) (branch_to_image k)
      (branchBase k) (branch_base_commutes k)
      (fun i j ↦ (branch_comp_base k i).trans (branch_comp_base k j).symm))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem chart_projection (i : Fin 4) :
    incidenceChart k i ≫ incidenceProjection k = branchBase k i :=
  (incidenceCover k).ι_glueMorphisms _ _ i

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem projection_structure :
    incidenceProjection k ≫ projectiveSpaceToBase k 2 = incidenceStructure k := by
  refine (incidenceCover k).hom_ext _ _ (fun i ↦ ?_)
  let j : Fin 4 := i
  change incidenceChart k j ≫ (incidenceProjection k ≫ projectiveSpaceToBase k 2) =
    incidenceChart k j ≫ incidenceStructure k
  rw [← Category.assoc, chart_projection, branch_base_commutes]

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem incidence_smooth : Smooth (incidenceStructure k) := by
  letI : ∀ i : (incidenceCover k).I₀, IsAffine ((incidenceCover k).X i) :=
    fun _ ↦ inferInstanceAs (IsAffine (BranchScheme k))
  refine HasRingHomProperty.of_source_openCover (P := @Smooth) (Q := RingHom.Smooth)
    (incidenceCover k) ?_
  intro i
  let j : Fin 4 := i
  apply HasRingHomProperty.appTop (P := @Smooth)
  change Smooth (incidenceChart k j ≫ incidenceStructure k)
  rw [chart_structure]
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (fermatPolynomial_smooth k)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem incidence_projective : projectiveOver (incidenceStructure k) (𝟙 _) :=
  OMA.Projectivity.absoluteProjectivity _ 8 (incidenceInclusion k) rfl

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem projection_projective :
    projectiveOver (incidenceProjection k) (projectiveSpaceToBase k 2) := by
  letI := OMA.Projectivity.projectiveSpaceBaseSeparated k 2
  exact OMA.Projectivity.relativeProjectivity _ _ 8 (incidenceInclusion k) (projection_structure k)

section PolynomialOverlap

variable [CharP k 2]

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private local instance overlapAlgebra : Algebra (A k) (B k) := (firstChart k).toAlgebra
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private local instance polynomialOverlapAlgebra : Algebra (A k)[X] (B k)[X] :=
  (affineLeft k).toAlgebra

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem overlap_isLocalization :
    IsLocalization (Submonoid.powers (parameter k)) (B k) := by
  refine IsLocalization.isLocalization_of_algEquiv (M := Submonoid.powers (parameter k))
    (S := Localization.Away (parameter k)) { (overlapLocalization k).symm with commutes' := ?_ }
  intro a
  exact overlapFromLocalization_algebraMap k a

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem affineLeft_isLocalization :
    IsLocalization.Away (C (parameter k)) (B k)[X] := by
  letI := overlap_isLocalization k
  have h := Polynomial.isLocalization (Submonoid.powers (parameter k)) (B k)
  rw [Submonoid.map_powers] at h
  exact h

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def overlapToLeft : Spec (.of (B k)[X]) ⟶ Spec (.of (A k)[X]) :=
  Spec.map (CommRingCat.ofHom (affineLeft k))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def overlapToRight : Spec (.of (B k)[X]) ⟶ Spec (.of (A k)[X]) :=
  Spec.map (CommRingCat.ofHom (affineRight k))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private local instance overlapToLeft_open : IsOpenImmersion (overlapToLeft k) := by
  letI := affineLeft_isLocalization k
  exact IsOpenImmersion.of_isLocalization (C (parameter k))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem overlapToLeft_range :
    (overlapToLeft k).opensRange = PrimeSpectrum.basicOpen (C (parameter k)) := by
  letI := affineLeft_isLocalization k
  apply TopologicalSpace.Opens.ext
  exact PrimeSpectrum.localization_away_comap_range _ (C (parameter k))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def overlapGenericMap : (B k)[X] →+* commonField k :=
  (algebraMap (commonRing k) (commonField k)).comp Polynomial.toLaurent

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem overlapGeneric_injective : Function.Injective (overlapGenericMap k) :=
  (IsFractionRing.injective (commonRing k) (commonField k)).comp Polynomial.toLaurent_injective

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem overlapGeneric_left :
    (overlapGenericMap k).comp (affineLeft k) = (genericBranch k 0).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro b
    simpa [affineLeft, branchCoeff, overlapGenericMap, IsScalarTower.algebraMap_apply (B k) (commonRing k) (commonField k)] using (genericBranch_C k 0 b).symm
  · simpa [affineLeft, overlapGenericMap] using (genericBranch_variable k 0).symm

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem overlapGeneric_right :
    (overlapGenericMap k).comp (affineRight k) = (genericBranch k 2).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro b
    simpa [affineRight, branchCoeff, overlapGenericMap, IsScalarTower.algebraMap_apply (B k) (commonRing k) (commonField k)] using (genericBranch_C k 2 b).symm
  · simpa [affineRight, overlapGenericMap, map_mul, IsScalarTower.algebraMap_apply (B k)
      (commonRing k) (commonField k)] using (genericBranch_variable k 2).symm

end PolynomialOverlap

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def baseU : (projectiveSpace k 2).Opens :=
  Proj.basicOpen (grading k (Fin 3)) (MvPolynomial.X 0)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem chart_preimage_ambient (i : Fin 4) (j : Fin 9) :
    incidenceChart k i ⁻¹ᵁ (incidenceInclusion k ⁻¹ᵁ
      Proj.basicOpen (grading k (Fin 9)) (MvPolynomial.X j)) =
      PrimeSpectrum.basicOpen (rows k i j) := by
  rw [← Scheme.Hom.comp_preimage, incidenceChart_comp]
  exact coordinates_preimage_var (pivot i) j (rows k i) (rows_pivot k i)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem chart_preimage_U (i : Fin 4) :
    incidenceChart k i ⁻¹ᵁ (incidenceProjection k ⁻¹ᵁ baseU k) =
      PrimeSpectrum.basicOpen (baseRows k i 0) := by
  rw [← Scheme.Hom.comp_preimage, chart_projection]
  exact coordinates_preimage_var (basePivot i) 0 (baseRows k i) (baseRows_pivot k i)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem chart_opens_eq (i : Fin 4) [IsOpenImmersion (incidenceChart k i)] :
    (incidenceChart k i).opensRange = incidenceInclusion k ⁻¹ᵁ
      Proj.basicOpen (grading k (Fin 9)) (MvPolynomial.X (pivot i)) := by
  ext z
  exact incidenceChart_range k i z

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem opens_eq_of_chart_preimages {Z : Scheme.{u}} {ι : Type}
    {S : ι → Scheme.{u}} (g : ∀ i, S i ⟶ Z)
    (covers : ∀ z : Z, ∃ i, z ∈ Set.range (g i))
    {U V : Z.Opens} (h : ∀ i, g i ⁻¹ᵁ U = g i ⁻¹ᵁ V) : U = V := by
  ext z
  obtain ⟨i, a, rfl⟩ := covers z
  exact Iff.of_eq (congrArg (fun W : (S i).Opens ↦ a ∈ W) (h i))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem two_charts_preimage_U [IsOpenImmersion (incidenceChart k 0)]
    [IsOpenImmersion (incidenceChart k 2)] :
    (incidenceChart k 0).opensRange ⊔ (incidenceChart k 2).opensRange =
      incidenceProjection k ⁻¹ᵁ baseU k := by
  have absorb (v w : (A k)[X]) :
      PrimeSpectrum.basicOpen v ⊔ PrimeSpectrum.basicOpen (v * w) =
        PrimeSpectrum.basicOpen v := by
    rw [PrimeSpectrum.basicOpen_mul]
    exact sup_eq_left.mpr inf_le_left
  have h (j : Fin 4) : PrimeSpectrum.basicOpen (rows k j (pivot 0)) ⊔
      PrimeSpectrum.basicOpen (rows k j (pivot 2)) =
        PrimeSpectrum.basicOpen (baseRows k j 0) := by
    fin_cases j
    · exact absorb 1 (C (parameter k))
    · exact absorb X (C (parameter k))
    · exact (sup_comm _ _).trans (absorb 1 (C (parameter k)))
    · exact (sup_comm _ _).trans (absorb X (C (parameter k)))
  have chartOpen (i j : Fin 4) [IsOpenImmersion (incidenceChart k j)] :
      incidenceChart k i ⁻¹ᵁ (incidenceChart k j).opensRange =
        PrimeSpectrum.basicOpen (rows k i (pivot j)) :=
    (congrArg (fun W : (incidenceScheme k).Opens ↦ incidenceChart k i ⁻¹ᵁ W)
      (chart_opens_eq k j)).trans (chart_preimage_ambient k i (pivot j))
  apply opens_eq_of_chart_preimages (incidenceChart k) (incidenceChart_covers k)
  intro i
  exact (incidenceChart k i).preimage_sup.trans
    ((congrArg₂ (fun V W : (BranchScheme k).Opens ↦ V ⊔ W)
      (chartOpen i 0) (chartOpen i 2)).trans ((h i).trans (chart_preimage_U k i).symm))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def overlapChart : Spec (.of (B k)[X]) ⟶ incidenceScheme k :=
  overlapToLeft k ≫ incidenceChart k 0

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem overlapChart_open : IsOpenImmersion (overlapChart k) := by
  letI := overlapToLeft_open k
  letI := incidenceChart_open k 0
  exact IsOpenImmersion.comp _ _

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem overlapChart_range [IsOpenImmersion (incidenceChart k 0)]
    [IsOpenImmersion (incidenceChart k 2)] [IsOpenImmersion (overlapChart k)] :
    (incidenceChart k 0).opensRange ⊓ (incidenceChart k 2).opensRange =
      (overlapChart k).opensRange := by
  letI := overlapToLeft_open k
  let l := incidenceChart k 0
  let r := incidenceChart k 2
  have h₀ : l ⁻¹ᵁ r.opensRange =
      (PrimeSpectrum.basicOpen (rows k 0 (pivot 2)) : (BranchScheme k).Opens) :=
    (congrArg (fun V : (incidenceScheme k).Opens ↦ l ⁻¹ᵁ V) (chart_opens_eq k 2)).trans
      (chart_preimage_ambient k 0 (pivot 2))
  have h₁ : (PrimeSpectrum.basicOpen (rows k 0 (pivot 2)) : (BranchScheme k).Opens) =
      (PrimeSpectrum.basicOpen (C (parameter k)) : (BranchScheme k).Opens) :=
    congrArg PrimeSpectrum.basicOpen (one_mul (C (parameter k) : (A k)[X]))
  have h : l ⁻¹ᵁ r.opensRange = (overlapToLeft k).opensRange :=
    h₀.trans (h₁.trans (overlapToLeft_range k).symm)
  calc
    _ = l ''ᵁ (l ⁻¹ᵁ r.opensRange) := (l.image_preimage_eq_opensRange_inf _).symm
    _ = l ''ᵁ (overlapToLeft k).opensRange :=
      congrArg (fun V : (BranchScheme k).Opens ↦ l ''ᵁ V) h
    _ = _ := (Scheme.Hom.opensRange_comp (overlapToLeft k) l).symm

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem overlapChart_right :
    overlapToRight k ≫ incidenceChart k 2 = overlapChart k := by
  let d := Spec.map (CommRingCat.ofHom (overlapGenericMap k))
  letI : IsDominant d := dominantSpecMap _ (overlapGeneric_injective k)
  letI := OMA.Projectivity.projectiveSpaceBaseSeparated k 8
  have edL : d ≫ overlapToLeft k = branchGeneric k 0 :=
    (spec_comp_ring _ _).symm.trans
      (congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a)) (overlapGeneric_left k))
  have edR : d ≫ overlapToRight k = branchGeneric k 2 :=
    (spec_comp_ring _ _).symm.trans
      (congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a)) (overlapGeneric_right k))
  rw [← cancel_mono (incidenceInclusion k)]
  apply ext_of_isDominant_of_isSeparated (projectiveSpaceToBase k 8) _ d
  · simp only [overlapChart, ← Category.assoc, edL, edR, branch_to_image]
  · simp only [overlapChart, Category.assoc, incidenceChart_comp, coordinates_base, ambient]
    rw [overlapToRight, overlapToLeft, ← spec_comp_ring, ← spec_comp_ring]
    exact (congrArg (fun a ↦ Spec.map (CommRingCat.ofHom a))
      (show (affineRight k).comp (algebraMap k (A k)[X]) =
        (affineLeft k).comp (algebraMap k (A k)[X]) by
          apply RingHom.ext
          intro a
          change affineRight k (C (algebraMap k (A k) a)) =
            affineLeft k (C (algebraMap k (A k) a))
          simp only [affineRight, affineLeft, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            Polynomial.coe_mapRingHom, Polynomial.map_C, RingHom.comp_apply]
          exact congrArg C ((branchCoeff_algebraMap k 2 a).trans
            (branchCoeff_algebraMap k 0 a).symm)))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private abbrev BaseVariables := {j : Fin 3 // j ≠ 0}

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def firstVariable : BaseVariables := ⟨1, by decide⟩
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def secondVariable : BaseVariables := ⟨2, by decide⟩

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem variable_cases (j : BaseVariables) : j = firstVariable ∨ j = secondVariable := by
  obtain ⟨j, h⟩ := j
  fin_cases j
  · contradiction
  · exact Or.inl rfl
  · exact Or.inr rfl

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem multiplySecond_injective :
    Function.Injective (MvPolynomial.aeval (R := k) (S₁ := MvPolynomial BaseVariables k)
      (fun j ↦ if j = firstVariable then MvPolynomial.X j
        else MvPolynomial.X firstVariable * MvPolynomial.X j)) := by
  let P := MvPolynomial BaseVariables k
  let F := FractionRing P
  let c : P →ₐ[k] F := IsScalarTower.toAlgHom k P F
  let v : P := MvPolynomial.X firstVariable
  let f : P →ₐ[k] P := MvPolynomial.aeval (fun j ↦
    if j = firstVariable then MvPolynomial.X j else v * MvPolynomial.X j)
  let g : P →ₐ[k] F := MvPolynomial.aeval (fun j ↦
    if j = firstVariable then c (MvPolynomial.X j) else (c v)⁻¹ * c (MvPolynomial.X j))
  have hv : c v ≠ 0 := by
    exact (map_ne_zero_iff _ (IsFractionRing.injective P F)).mpr (MvPolynomial.X_ne_zero _)
  have hf (j : BaseVariables) : f (MvPolynomial.X j) =
      if j = firstVariable then MvPolynomial.X j else v * MvPolynomial.X j :=
    MvPolynomial.aeval_X _ _
  have hg (j : BaseVariables) : g (MvPolynomial.X j) =
      if j = firstVariable then c (MvPolynomial.X j) else (c v)⁻¹ * c (MvPolynomial.X j) :=
    MvPolynomial.aeval_X _ _
  have h : g.comp f = c := by
    apply MvPolynomial.algHom_ext
    intro j
    change g (f (MvPolynomial.X j)) = c (MvPolynomial.X j)
    obtain rfl | rfl := variable_cases j
    · rw [hf, if_pos rfl, hg, if_pos rfl]
    · have hn : secondVariable ≠ firstVariable := by decide
      rw [hf, if_neg hn, map_mul]
      change g (MvPolynomial.X firstVariable) * g (MvPolynomial.X secondVariable) = _
      rw [hg, hg, if_pos rfl, if_neg hn, ← mul_assoc]
      change c v * (c v)⁻¹ * _ = _
      rw [mul_inv_cancel₀ hv, one_mul]
  have hh : Function.Injective (g ∘ f) := by
    change Function.Injective (g.comp f)
    rw [h]
    exact IsFractionRing.injective P F
  change Function.Injective f
  exact Function.Injective.of_comp hh

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def variablesEquiv : BaseVariables ≃ Fin 2 :=
  Equiv.ofBijective (fun j ↦ if j = firstVariable then 0 else 1) (by decide)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def polynomialPlaneEquiv : MvPolynomial BaseVariables k ≃ₐ[k] k[X][X] :=
  (MvPolynomial.renameEquiv k variablesEquiv).trans
    ((MvPolynomial.finSuccEquiv k 1).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv k (Fin 1))))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def planePolynomialMap : k[X][X] →ₐ[k] (A k)[X] :=
  Polynomial.mapAlgHom (IsScalarTower.toAlgHom k k[X] (A k))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem planePolynomialMap_injective :
    Function.Injective (planePolynomialMap k) := by
  change Function.Injective (Polynomial.map (inc (1 + (X : k[X]) ^ 3)))
  apply Polynomial.map_injective
  intro a b e
  let p : k[X] := 1 + X ^ 3
  have h (z : k[X]) : coord p 0 (inc p z) = z := by
    simpa only [Fin.val_zero, pow_zero, mul_one, if_true] using (coord_term p z 0 0)
  change inc p a = inc p b at e
  exact (h a).symm.trans ((congrArg (coord p 0) e).trans (h b))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem branchBaseEval_injective :
    Function.Injective (MvPolynomial.aeval (R := k) (S₁ := (A k)[X])
      (fun j : BaseVariables ↦ baseRows k 0 j.1)) := by
  let P := MvPolynomial BaseVariables k
  let f : P →ₐ[k] P := MvPolynomial.aeval (fun j ↦ if j = firstVariable
    then MvPolynomial.X j else MvPolynomial.X firstVariable * MvPolynomial.X j)
  have h : (planePolynomialMap k).comp ((polynomialPlaneEquiv k).toAlgHom.comp f) =
      MvPolynomial.aeval (fun j : BaseVariables ↦ baseRows k 0 j.1) := by
    apply MvPolynomial.algHom_ext
    intro j
    obtain rfl | rfl := variable_cases j
    · simp [f, polynomialPlaneEquiv, variablesEquiv, planePolynomialMap, baseRows, firstVariable, MvPolynomial.finSuccEquiv_X_zero]
    · have hs : MvPolynomial.finSuccEquiv k 1 (MvPolynomial.X 1) =
          Polynomial.C (MvPolynomial.X 0) :=
        MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
      simp [f, polynomialPlaneEquiv, variablesEquiv, planePolynomialMap, baseRows,
        firstVariable, secondVariable, parameter]
      rw [MvPolynomial.finSuccEquiv_X_zero, hs, Polynomial.map_X, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_C]
      have he : (MvPolynomial.uniqueAlgEquiv k (Fin 1)) (MvPolynomial.X 0) = X :=
        MvPolynomial.eval₂_X _ _ _
      exact (congrArg (fun t : k[X] ↦
        (X : (A k)[X]) * C (inc (1 + (X : k[X]) ^ 3) t)) he).trans (mul_comm _ _)
  rw [← h]
  exact (planePolynomialMap_injective k).comp
    ((polynomialPlaneEquiv k).injective.comp (multiplySecond_injective k))

open OMA.AffineSections

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def baseOpenChart (k : Type u) [Field k] :
    Spec (.of (Chart (k := k) (0 : Fin 3))) ⟶ projectiveSpace k 2 :=
  (standardCover (k := k) (σ := Fin 3)).f (0 : Fin 3)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private local instance baseOpenChart_open (k : Type u) [Field k] : IsOpenImmersion (baseOpenChart k) :=
  (standardCover (k := k) (σ := Fin 3)).map_prop (0 : Fin 3)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem baseOpen_range : (baseOpenChart k).opensRange = baseU k :=
  Proj.opensRange_awayι (grading k (Fin 3)) _ (MvPolynomial.isHomogeneous_X k 0) Nat.one_pos

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem projection_dominant : IsDominant (incidenceProjection k) := by
  letI : IsIntegral (projectiveSpace k 2) := projectiveSpace_integral (k := k) 2
  letI : Nontrivial (Chart (k := k) (0 : Fin 3)) :=
    (equivalence (k := k) (0 : Fin 3)).injective.nontrivial
  letI : Nonempty (Spec (.of (Chart (k := k) (0 : Fin 3)))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (Chart (k := k) (0 : Fin 3))))
  letI : IsDominant (baseOpenChart k) :=
    ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace (⇑(baseOpenChart k))
      (baseOpenChart k).isOpenEmbedding.isOpenMap⟩
  let c := coordRing (k := k) (0 : Fin 3) (baseRows k 0)
  have hinv : Function.Injective (chartInv (k := k) (0 : Fin 3)) := by
    intro a b e
    obtain ⟨a, rfl⟩ := chartMap_surjective (k := k) (0 : Fin 3) a
    obtain ⟨b, rfl⟩ := chartMap_surjective (k := k) (0 : Fin 3) b
    exact congrArg (chartMap (k := k) (0 : Fin 3))
      ((leftInverse_chartInv (k := k) (0 : Fin 3) a).symm.trans
        (e.trans (leftInverse_chartInv (k := k) (0 : Fin 3) b)))
  have hc : Function.Injective c := (branchBaseEval_injective k).comp hinv
  letI : IsDominant (Spec.map (CommRingCat.ofHom c)) := dominantSpecMap c hc
  haveI : IsDominant (incidenceChart k 0 ≫ incidenceProjection k) := by
    rw [chart_projection]
    change IsDominant (Spec.map (CommRingCat.ofHom c) ≫ baseOpenChart k)
    infer_instance
  exact IsDominant.of_comp (incidenceChart k 0) (incidenceProjection k)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem projection_surjective : Surjective (incidenceProjection k) := by
  letI := projection_dominant k
  letI := OMA.Projectivity.projectiveSpaceBaseSeparated k 2
  letI := OMA.ProjectiveProper.projectiveSpace_proper k 8
  haveI : IsProper (incidenceStructure k) := by
    unfold incidenceStructure
    infer_instance
  haveI : IsProper (incidenceProjection k ≫ projectiveSpaceToBase k 2) := by
    rw [projection_structure]
    infer_instance
  exact OMA.ProjectiveProper.dominant_over_proper_isSurjective _ (projectiveSpaceToBase k 2)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def baseSection : Γ(projectiveSpace k 2, baseU k) :=
  (chartIsoAt (baseOpenChart k) _ (baseOpen_range k).symm).symm (ratio 0 1)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem baseSection_pull (h : ⊤ ≤ (baseOpenChart k) ⁻¹ᵁ baseU k) :
    pull (baseOpenChart k) (baseU k) h (baseSection k) = ratio 0 1 := by
  exact (chartIsoAt_eq_pull (baseOpenChart k) _ (baseOpen_range k).symm h _).symm.trans
    (RingEquiv.apply_symm_apply _ _)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem baseSection_ne_zero : baseSection k ≠ 0 := by
  intro h
  have e := baseSection_pull k (by rw [← baseOpen_range]; exact pull_range _)
  rw [h, map_zero] at e
  exact Polynomial.X_ne_zero ((coordRing_ratio (k := k) 0 1
    (baseRows k 0) (baseRows_pivot k 0)).symm.trans
      ((congrArg (coordRing (k := k) 0 (baseRows k 0)) e.symm).trans (map_zero _)))

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem overlap_pull (h : ⊤ ≤ (overlapChart k ≫ incidenceProjection k) ⁻¹ᵁ baseU k) :
    pull (overlapChart k ≫ incidenceProjection k) (baseU k) h (baseSection k) =
      (X : (B k)[X]) := by
  let c := coordRing (k := k) 0 (baseRows k 0)
  let a := (affineLeft k).comp c
  have e : overlapChart k ≫ incidenceProjection k =
      Spec.map (CommRingCat.ofHom a) ≫ baseOpenChart k := by
    unfold overlapChart overlapToLeft
    rw [Category.assoc, chart_projection]
    change _ ≫ Spec.map (CommRingCat.ofHom c) ≫ baseOpenChart k = _
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (fun m ↦ m ≫ baseOpenChart k) (spec_comp_ring _ _).symm)
  have hbase : ⊤ ≤ baseOpenChart k ⁻¹ᵁ baseU k := by
    rw [← baseOpen_range]
    exact pull_range _
  calc
    _ = pull (Spec.map (CommRingCat.ofHom a) ≫ baseOpenChart k) (baseU k)
        (by rw [← e]; exact h) (baseSection k) := OMA.Test.pull_congr e _ _ _ _
    _ = a (ratio 0 1) := by rw [pull_comp a _ _ hbase, baseSection_pull]
    _ = _ := by
      change affineLeft k (c (ratio 0 1)) = _
      rw [coordRing_ratio (k := k) 0 1 (baseRows k 0) (baseRows_pivot k 0)]
      exact Polynomial.map_X _

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def pointCoordinates : Fin 3 → k := ![1, 0, 0]

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def pointMap : Spec (.of k) ⟶ projectiveSpace k 2 :=
  coordinates (k := k) 0 (pointCoordinates k)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def basePoint : projectiveSpace k 2 :=
  pointMap k ⟨⊥, inferInstance⟩

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem pointMap_value (q : Spec (.of k)) : pointMap k q = basePoint k := by
  letI : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  exact congrArg (pointMap k) (Subsingleton.elim _ _)

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem basePoint_mem : basePoint k ∈ baseU k := by
  change (⟨⊥, inferInstance⟩ : PrimeSpectrum k) ∈ (pointMap k) ⁻¹ᵁ baseU k
  rw [pointMap, baseU, coordinates_preimage_var (k := k) 0 0 (pointCoordinates k) rfl]
  exact Ideal.one_notMem _

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private def specializeBranch : (A k)[X] →ₐ[k] A k :=
  { Polynomial.evalRingHom (0 : A k) with
    commutes' := fun a ↦ by
      change Polynomial.evalRingHom 0 (C (algebraMap k (A k) a)) = _
      simp }

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem branchSpecialization (i : Fin 4) (hi : i = 0 ∨ i = 2) :
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : A k))) ≫ branchBase k i =
      Spec.map (CommRingCat.ofHom (algebraMap k (A k))) ≫ pointMap k := by
  have e : basePivot i = 0 := by rcases hi with rfl | rfl <;> rfl
  unfold branchBase pointMap
  change Spec.map (CommRingCat.ofHom (specializeBranch k).toRingHom) ≫ _ =
    Spec.map (CommRingCat.ofHom (Algebra.ofId k (A k)).toRingHom) ≫ _
  rw [coordinates_comp _ _ (baseRows_pivot k i), e,
    coordinates_comp _ _ (rfl : pointCoordinates k 0 = 1) (Algebra.ofId k (A k))]
  congr 1
  funext j
  change Polynomial.evalRingHom (0 : A k) (baseRows k i j) =
    algebraMap k (A k) (pointCoordinates k j)
  rcases hi with rfl | rfl <;> fin_cases j <;> simp [baseRows, pointCoordinates]

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem branchFiber (i : Fin 4) (hi : i = 0 ∨ i = 2) (z : Spec (.of (A k))) :
    incidenceProjection k (incidenceChart k i
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : A k))) z)) = basePoint k := by
  rw [← Scheme.Hom.comp_apply, chart_projection, ← Scheme.Hom.comp_apply,
    branchSpecialization k i hi, Scheme.Hom.comp_apply, pointMap_value]

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem overlapFiber (z : Spec (.of (B k))) :
    incidenceProjection k (overlapChart k
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : B k))) z)) = basePoint k := by
  have h : Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : B k))) ≫ overlapToLeft k =
      Spec.map (CommRingCat.ofHom (firstChart k)) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : A k))) := by
    unfold overlapToLeft
    rw [← spec_comp_ring, ← spec_comp_ring, OMA.Test.affineLeft_eval_zero]
  rw [overlapChart, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (g := overlapToLeft k), h,
    Scheme.Hom.comp_apply]
  exact branchFiber k 0 (Or.inl rfl) _

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 120000 in
private theorem incidenceFermatCharts : Nonempty (OMA.Test.FermatCharts k (incidenceProjection k)) := by
  letI := incidenceChart_open k 0
  letI := incidenceChart_open k 2
  letI := overlapChart_open k
  refine ⟨OMA.Test.fermatChartsFromMorphisms (incidenceProjection k)
    (incidenceChart k 0) (incidenceChart k 2) (overlapChart k) rfl (overlapChart_right k)
    (overlapChart_range k) (baseU k) (two_charts_preimage_U k) (baseSection k)
    (baseSection_ne_zero k) (overlap_pull k _) (basePoint k) (basePoint_mem k)
    (overlapFiber k) (branchFiber k 0 (Or.inl rfl)) (branchFiber k 2 (Or.inr rfl))⟩

end
end OMA.Incidence


namespace OMA.Test

open OMA.S_mo_370264

set_option maxHeartbeats 2500000 in
private theorem fermatIncidenceWitness :
    ∃ (X Y : Scheme.{u})
      (x : X ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod 2))))
      (y : Y ⟶ Spec (CommRingCat.of (ULift.{u} (ZMod 2)))) (f : X ⟶ Y),
      f ≫ y = x ∧ IsIntegral X ∧ IsIntegral Y ∧ Smooth x ∧ Smooth y ∧
      projectiveOver x (𝟙 _) ∧ projectiveOver y (𝟙 _) ∧ Surjective f ∧ projectiveOver f y ∧
      1 < topologicalKrullDim Y ∧ Nonempty (FermatCharts (ULift.{u} (ZMod 2)) f) := by
  let k := ULift.{u} (ZMod 2)
  exact ⟨OMA.Incidence.incidenceScheme k, projectiveSpace k 2,
    OMA.Incidence.incidenceStructure k, projectiveSpaceToBase k 2,
    OMA.Incidence.incidenceProjection k, OMA.Incidence.projection_structure k,
    OMA.Incidence.incidence_integral k, OMA.ProjectiveChart.projectiveSpace_integral (k := k) 2,
    OMA.Incidence.incidence_smooth k, OMA.ProjectiveChart.projectiveSpace_smooth (k := k) 2,
    OMA.Incidence.incidence_projective k, OMA.Projectivity.projectiveSpaceOverBase k 2,
    OMA.Incidence.projection_surjective k, OMA.Incidence.projection_projective k,
    OMA.ProjectiveChart.projectivePlane_dimension (k := k), OMA.Incidence.incidenceFermatCharts k⟩

end OMA.Test

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370264.main) := by
  obtain ⟨X, Y, x, y, f, he, hX, hY, hx, hy, hpx, hpy, hf, hpf, hd, ⟨D⟩⟩ :=
    OMA.Test.fermatIncidenceWitness
  intro h
  obtain ⟨I, hI⟩ := h _ X Y x y f he hX hY hx hy hpx hpy hf hpf hd
  exact OMA.Test.not_torsionFree_of_cech D.toCechTorsion I (hI 1)

