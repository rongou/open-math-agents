import OMAStatements.S_mo_453376

/- Crux (flat resolutions compute derived extension of scalars).
For every universe-u commutative ring A, every universe-u commutative ring B,
every ring homomorphism a : A →+* B, every A-module M, every cochain complex P
of A-modules indexed by ℤ, every quasi-isomorphism p : P ⟶ M[0], and every
integer i ≥ 0, if P is termwise flat and P^j is zero for all integers j > 0,
then H^(-i)(B ⊗[A] P) is zero if and only if the value at M of the i-th
left derived functor of extension of scalars along a is zero.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OMA.S_mo_453376
open scoped TensorProduct

universe u

namespace OMA.TorDimensionProof

noncomputable section

private instance toSheafPreservesFiniteColimits {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{u} (ringSheaf R)) := by
  refine ⟨fun J _ _ => ⟨fun {K} => ?_⟩⟩
  let A := ringSheaf R
  let G := SheafOfModules.forget.{u} A
  let F := PresheafOfModules.sheafification.{u} (R := A) (𝟙 A.obj)
  let U := SheafOfModules.toSheaf.{u} A
  let adj : F ⊣ G := PresheafOfModules.sheafificationAdjunction (𝟙 A.obj)
  haveI : F.IsLeftAdjoint := adj.isLeftAdjoint
  haveI : IsIso adj.counit := inferInstance
  haveI : PreservesFiniteColimits (F ⋙ U) := by
    let e := PresheafOfModules.sheafificationCompToSheaf.{u} (R := A) (𝟙 A.obj)
    exact preservesFiniteColimits_of_natIso e.symm
  haveI : PreservesColimit (K ⋙ G ⋙ F) U :=
    preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves F (colimit.isColimit (K ⋙ G)))
      (isColimitOfPreserves (F ⋙ U) (colimit.isColimit (K ⋙ G)))
  exact preservesColimit_of_iso_diagram U (Functor.isoWhiskerLeft K (asIso adj.counit) ≪≫ K.rightUnitor)

private abbrev sheafAbStalk {T : TopCat.{u}} (x : T) :
    T.Sheaf AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  TopCat.Sheaf.forget _ T ⋙ TopCat.Presheaf.stalkFunctor _ x

private abbrev abStalk {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u})
    (x : T) : Modules R ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.toSheaf (ringSheaf R) ⋙ sheafAbStalk x

private instance abStalkAdditive {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u})
    (x : T) : (abStalk R x).Additive := by
  refine ⟨?_⟩
  intro M N f g
  let F := SheafOfModules.toSheaf.{u} (ringSheaf R)
  let G := TopCat.Sheaf.forget AddCommGrpCat.{u} T
  let H := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  haveI : F.Additive := inferInstanceAs
    (SheafOfModules.toSheaf.{u} (ringSheaf R)).Additive
  haveI : G.Additive := inferInstanceAs (TopCat.Sheaf.forget AddCommGrpCat.{u} T).Additive
  haveI : H.Additive := inferInstanceAs
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).Additive
  change H.map (G.map (F.map (f + g))) =
    H.map (G.map (F.map f)) + H.map (G.map (F.map g))
  erw [F.map_add, G.map_add, H.map_add]

private instance abStalkPreservesHomology {T : TopCat.{u}}
    (R : T.Sheaf CommRingCat.{u}) (x : T) : (abStalk R x).PreservesHomology := by
  let F := SheafOfModules.toSheaf.{u} (ringSheaf R)
  let G := TopCat.Sheaf.forget AddCommGrpCat.{u} T ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  let hFL : PreservesFiniteLimits F := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.toSheaf.{u} (ringSheaf R)))
  let hFC : PreservesFiniteColimits F := toSheafPreservesFiniteColimits R
  let hGL : PreservesFiniteLimits G := inferInstanceAs
    (PreservesFiniteLimits (TopCat.Sheaf.forget AddCommGrpCat.{u} T ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x))
  let hGC : PreservesFiniteColimits G := inferInstanceAs
    (PreservesFiniteColimits (TopCat.Sheaf.forget AddCommGrpCat.{u} T ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x))
  have h : PreservesFiniteLimits (F ⋙ G) ∧ PreservesFiniteColimits (F ⋙ G) :=
    ⟨@comp_preservesFiniteLimits _ _ _ _ _ _ F G hFL hGL,
      @comp_preservesFiniteColimits _ _ _ _ _ _ F G hFC hGC⟩
  exact ((abStalk R x).exact_tfae.out 3 2).mp h

private def presheafModuleStalk {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u})
    (x : T) : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) ⥤
      ModuleCat.{u} (R.stalk x) where
  obj M := ModuleCat.of (R.stalk x) ↑(TopCat.Presheaf.stalk M.presheaf x)
  map {M N} g := ModuleCat.ofHom
    { ((TopCat.Presheaf.stalkFunctor _ x).map ((PresheafOfModules.toPresheaf _).map g)).hom with
      map_smul' := by
        intro a b
        letI : Module (R.stalk x) ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := T)
            N.presheaf x) :=
          PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
            (R := R) N x
        letI : Module (R.stalk x) ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := T)
            M.presheaf x) :=
          PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
            (R := R) M x
        let g' : M.presheaf ⟶ N.presheaf := (PresheafOfModules.toPresheaf _).map g
        let gx : TopCat.Presheaf.stalk M.presheaf x ⟶ TopCat.Presheaf.stalk N.presheaf x :=
          (TopCat.Presheaf.stalkFunctor _ x).map g'
        change gx (a • b) = a • gx b
        obtain ⟨U, hx, r, rfl⟩ := R.exists_germ_eq a
        obtain ⟨V, hVU, hxV, m, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq M.presheaf b hx
        erw [← R.germ_res_apply (homOfLE hVU) x hxV r, ← M.germ_smul x V hxV]
        have hg (v : M.obj (op V)) :
            gx (TopCat.Presheaf.germ M.presheaf V x hxV v) =
              TopCat.Presheaf.germ N.presheaf V x hxV (g.app (op V) v) :=
          TopCat.Presheaf.stalkFunctor_map_germ_apply V x hxV g' v
        erw [hg, hg, ← N.germ_smul x V hxV]
        exact congrArg (TopCat.Presheaf.germ N.presheaf V x hxV) ((g.app (op V)).hom.map_smul _ _) }
  map_id M := by
    ext b
    let F := PresheafOfModules.toPresheaf (R ⋙ forget₂ _ _) ⋙ TopCat.Presheaf.stalkFunctor _ x
    change F.map (𝟙 M) b = b
    erw [F.map_id]
    rfl
  map_comp {M N L} f g := by
    ext b
    let F := PresheafOfModules.toPresheaf (R ⋙ forget₂ _ _) ⋙ TopCat.Presheaf.stalkFunctor _ x
    change F.map (f ≫ g) b = F.map g (F.map f b)
    erw [F.map_comp]
    rfl

private def moduleStalk {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u})
    (x : T) : Modules R ⥤ ModuleCat.{u} (R.presheaf.stalk x) :=
  SheafOfModules.forget.{u} (ringSheaf R) ⋙ presheafModuleStalk R.presheaf x

private instance moduleStalkAdditive {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u})
    (x : T) : (moduleStalk R x).Additive := by
  refine ⟨?_⟩
  intro X Y f g
  let D := forget₂ (ModuleCat.{u} (R.presheaf.stalk x)) AddCommGrpCat.{u}
  haveI : D.Additive := inferInstanceAs
    (forget₂ (ModuleCat.{u} (R.presheaf.stalk x)) AddCommGrpCat.{u}).Additive
  apply D.map_injective
  erw [D.map_add]
  exact (abStalk R x).map_add

private instance moduleStalkExact {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u})
    (x : T) : (moduleStalk R x).PreservesHomology := by
  letI := moduleStalkAdditive R x
  apply ((moduleStalk R x).exact_tfae.out 1 2).mp
  intro S hS
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
  have h := hS.map (abStalk R x)
  have h' := (ShortComplex.ab_exact_iff_function_exact _).1 h
  exact h'

private theorem moduleStalkFlat {T : TopCat.{u}} {R : T.Sheaf CommRingCat.{u}}
    (x : T) (M : Modules R) (h : FlatSheaf M) :
    Module.Flat (R.presheaf.stalk x) ((moduleStalk R x).obj M) :=
  h x

private theorem flatKernel {A : Type u} [CommRing A] (S : ShortComplex (ModuleCat.{u} A))
    (hS : S.ShortExact) [Module.Flat A S.X₂] [Module.Flat A S.X₃] :
    Module.Flat A S.X₁ := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ f hf
  have hinj (V : Type u) [AddCommGroup V] [Module A V] :
      Function.Injective (S.f.hom.lTensor V) :=
    LinearMap.lTensor_injective_of_exact_of_flat S.g.hom
      (ModuleCat.epi_iff_surjective _ |>.1 hS.epi_g) S.f.hom
      (ModuleCat.mono_iff_injective _ |>.1 hS.mono_f)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact) V
  have hmid := (Module.Flat.iff_lTensor_preserves_injective_linearMap.1
    (show Module.Flat A S.X₂ from inferInstance)) f hf
  intro x y h
  apply ((LinearMap.lTensor_inj_iff_rTensor_inj N S.f.hom).1 (hinj N))
  apply hmid
  have comm (t : S.X₁ ⊗[A] N) :
      f.lTensor S.X₂ (S.f.hom.rTensor N t) =
        S.f.hom.rTensor N' (f.lTensor S.X₁ t) := by
    have eq : (f.lTensor S.X₂).comp (S.f.hom.rTensor N) =
        (S.f.hom.rTensor N').comp (f.lTensor S.X₁) := by simp
    exact LinearMap.congr_fun eq t
  exact (comm x).trans ((congrArg (S.f.hom.rTensor N') h).trans (comm y).symm)

private theorem extendShortExact {A B : Type u} [CommRing A] [CommRing B] (a : A →+* B)
    (S : ShortComplex (ModuleCat.{u} A)) (hS : S.ShortExact)
    [Module.Flat A S.X₃] :
    let E := ModuleCat.extendScalars.{u} a
    letI : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj a).isLeftAdjoint
    letI : E.Additive := by
      have := preservesBinaryBiproducts_of_preservesBinaryCoproducts E
      exact Functor.additive_of_preservesBinaryBiproducts _
    (S.map E).ShortExact := by
  intro E
  haveI := hS.epi_g
  have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact
  letI := a.toAlgebra
  have inj : Function.Injective (S.f.hom.lTensor B) :=
    LinearMap.lTensor_injective_of_exact_of_flat S.g.hom
      (ModuleCat.epi_iff_surjective _ |>.1 hS.epi_g) S.f.hom
      (ModuleCat.mono_iff_injective _ |>.1 hS.mono_f) ex B
  refine ShortComplex.ShortExact.mk' ?_ ?_ (E.map_epi S.g)
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    change Function.Exact (S.f.hom.lTensor B) (S.g.hom.lTensor B)
    exact lTensor_exact B ex (ModuleCat.epi_iff_surjective _ |>.1 hS.epi_g)
  · apply (ModuleCat.mono_iff_injective _).2
    exact inj

private def extend {A B : Type u} [CommRing A] [CommRing B] (a : A →+* B) :
    ModuleCat.{u} A ⥤ ModuleCat.{u} B := ModuleCat.extendScalars a

private instance extendLeft {A B : Type u} [CommRing A] [CommRing B] (a : A →+* B) :
    (extend a).IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj a).isLeftAdjoint

private instance extendAdd {A B : Type u} [CommRing A] [CommRing B] (a : A →+* B) :
    (extend a).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (extend a)
  exact Functor.additive_of_preservesBinaryBiproducts _

private theorem cyclesShortExact {A : Type u} [CommRing A]
    (K : CochainComplex (ModuleCat.{u} A) ℤ) (hK : K.Acyclic) (j : ℤ) :
    (ShortComplex.mk (K.iCycles j) (K.toCycles j (j + 1))
      (by simp [← cancel_mono (K.iCycles (j + 1))])).ShortExact := by
  let S := ShortComplex.mk (K.iCycles j) (K.toCycles j (j + 1))
    (by simp [← cancel_mono (K.iCycles (j + 1))])
  have hnext (j : ℤ) : (ComplexShape.up ℤ).next j = j + 1 :=
    (ComplexShape.up ℤ).next_eq' rfl
  have hEpi : Epi (K.toCycles j (j + 1)) := by
    have hprev : (ComplexShape.up ℤ).prev (j + 1) = j :=
      (ComplexShape.up ℤ).prev_eq' rfl
    have hex := (K.exactAt_iff' j (j + 1) ((j + 1) + 1) hprev (hnext _)).1 (hK (j + 1))
    have h := hex.epi_toCycles
    rw [← K.toCycles_cyclesIsoSc'_hom j (j + 1) ((j + 1) + 1) hprev (hnext _)] at h
    let e := K.cyclesIsoSc' j (j + 1) ((j + 1) + 1) hprev (hnext _)
    haveI : Epi (K.toCycles j (j + 1) ≫ e.hom) := h
    rw [← Category.comp_id (K.toCycles j (j + 1)), ← e.hom_inv_id, ← Category.assoc]
    infer_instance
  refine ShortComplex.ShortExact.mk' (S.exact_of_f_is_kernel ?_) inferInstance hEpi
  let L := K.cyclesIsKernel j (j + 1) (hnext j)
  refine KernelFork.IsLimit.ofι' _ _ (fun g hg => ?_)
  have w : g ≫ K.d j (j + 1) = 0 := by
    rw [← K.toCycles_i j (j + 1), ← Category.assoc, hg, zero_comp]
  exact ⟨L.lift (KernelFork.ofι g w), Fork.IsLimit.lift_ι L⟩

private theorem extendAcyclic {A B : Type u} [CommRing A] [CommRing B]
    (a : A →+* B) (K : CochainComplex (ModuleCat.{u} A) ℤ) (hK : K.Acyclic)
    (hflat : ∀ j : ℤ, Module.Flat A (K.X j))
    (hbounded : ∀ j : ℤ, 0 < j → IsZero (K.X j)) :
    (((extend a).mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
  have step (j : ℤ) : Module.Flat A (K.cycles (j + 1)) → Module.Flat A (K.cycles j) := by
    intro h
    letI := hflat j
    exact flatKernel _ (cyclesShortExact K hK j)
  have all (j : ℤ) : Module.Flat A (K.cycles j) := by
    have base (j : ℤ) (hj : 0 < j) : Module.Flat A (K.cycles j) := by
      letI : Subsingleton (K.X j) := (ModuleCat.isZero_iff_subsingleton.1 (hbounded _ hj))
      letI : Subsingleton (K.cycles j) :=
        ((ModuleCat.mono_iff_injective _).1 (inferInstance : Mono (K.iCycles j))).subsingleton
      infer_instance
    by_cases hj : 0 < j
    · exact base j hj
    have recFlat (n : ℤ) (hn : 0 ≤ n) : Module.Flat A (K.cycles (-n)) := by
      refine Int.leInduction (m := 0)
        (motive := fun n _ => Module.Flat A (K.cycles (-n))) ?_ ?_ n hn
      · exact (congrArg (fun k : ℤ => Module.Flat A (K.cycles k)) (neg_zero (G := ℤ))).mpr
          (step 0 (base 1 (by norm_num)))
      · intro n hn ih
        apply step
        rw [show -(n + 1) + 1 = -n by omega]
        exact ih
    exact (congrArg (fun k : ℤ => Module.Flat A (K.cycles k)) (neg_neg j)).mp
      (recFlat (-j) (by omega))

  intro j
  haveI := all j
  haveI := all (j - 1 + 1)
  haveI := all (j + 1)
  have h₁ := extendShortExact a _ (cyclesShortExact K hK (j - 1))
  have h₂ := extendShortExact a _ (cyclesShortExact K hK j)
  haveI := all (j + 1 + 1)
  have h₃ := extendShortExact a _ (cyclesShortExact K hK (j + 1))
  let E := extend a
  have hpred : (ComplexShape.up ℤ).prev j = j - 1 :=
    (ComplexShape.up ℤ).prev_eq' (show j - 1 + 1 = j by omega)
  have hnext : (ComplexShape.up ℤ).next j = j + 1 := (ComplexShape.up ℤ).next_eq' rfl
  apply ((E.mapHomologicalComplex (.up ℤ)).obj K).exactAt_iff' (j - 1) j (j + 1) hpred hnext |>.2
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
  change Function.Exact (E.map (K.d (j - 1) j)).hom (E.map (K.d j (j + 1))).hom
  rw [← K.toCycles_i (j - 1) j, ← K.toCycles_i j (j + 1), E.map_comp, E.map_comp]
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h₂.exact
  change Function.Exact (E.map (K.iCycles j)).hom (E.map (K.toCycles j (j + 1))).hom at he
  have hn := (ModuleCat.mono_iff_injective _).1 h₃.mono_f
  have hs := (ModuleCat.epi_iff_surjective _).1 h₁.epi_g
  change Function.Injective (E.map (K.iCycles (j + 1))).hom at hn
  change Function.Surjective (E.map (K.toCycles (j - 1) ((j - 1) + 1))).hom at hs
  rw [show j - 1 + 1 = j by omega] at hs
  intro y
  change (E.map (K.iCycles (j + 1))).hom ((E.map (K.toCycles j (j + 1))).hom y) = 0 ↔
    ∃ x, (E.map (K.iCycles j)).hom ((E.map (K.toCycles (j - 1) j)).hom x) = y
  rw [← map_zero ((E.map (K.iCycles (j + 1))).hom), hn.eq_iff, he y]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ := hs z
    exact ⟨x, hz⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩

private theorem flatProd {A : Type u} [CommRing A] (P Q : ModuleCat.{u} A)
    [Module.Flat A P] [Module.Flat A Q] : Module.Flat A (P × Q) := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N N' _ _ _ _ f hf
  let e := TensorProduct.prodLeft A A P Q N
  let e' := TensorProduct.prodLeft A A P Q N'
  let g := (f.lTensor P).prodMap (f.lTensor Q)
  have hcomm : e'.toLinearMap.comp (f.lTensor (P × Q)) = g.comp e.toLinearMap := by
    apply TensorProduct.ext'
    rintro ⟨x, y⟩ z
    simp [e, e', g]
  intro x y hxy
  apply e.injective
  have h := congrArg e' hxy
  have hc (z : (P × Q) ⊗[A] N) : e' (f.lTensor (P × Q) z) = g (e z) :=
    LinearMap.congr_fun hcomm z
  rw [hc, hc] at h
  apply Prod.ext
  · exact (Module.Flat.iff_lTensor_preserves_injective_linearMap.1 (show Module.Flat A P from inferInstance) f hf)
      (congrArg Prod.fst h)
  · exact (Module.Flat.iff_lTensor_preserves_injective_linearMap.1 (show Module.Flat A Q from inferInstance) f hf)
      (congrArg Prod.snd h)

private theorem coneAcyclic {C : Type u} [Category C] [Abelian C]
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    QuasiIso φ ↔ (CochainComplex.mappingCone φ).Acyclic := by
  change HomologicalComplex.quasiIso C (.up ℤ) φ ↔ _
  rw [← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ((HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)).trans
      (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _)

private def mapExtendIso {C D : Type u} [Category C] [Category D] [Preadditive C]
    [Preadditive D] [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.Additive]
    (K : ChainComplex C ℕ) :
    (F.mapHomologicalComplex (.up ℤ)).obj (K.extend ComplexShape.embeddingDownNat) ≅
      ((F.mapHomologicalComplex (.down ℕ)).obj K).extend ComplexShape.embeddingDownNat := by
  let e := ComplexShape.embeddingDownNat
  let FK := (F.mapHomologicalComplex (.down ℕ)).obj K
  let K₁ := (F.mapHomologicalComplex (.up ℤ)).obj (K.extend e)
  let K₂ := FK.extend e
  have z (n : ℤ) (hn : ¬ ∃ k : ℕ, e.f k = n) : IsZero (K₁.X n) ∧ IsZero (K₂.X n) :=
    ⟨F.map_isZero (K.isZero_extend_X e n (fun k hk => hn ⟨k, hk⟩)),
      FK.isZero_extend_X e n (fun k hk => hn ⟨k, hk⟩)⟩
  classical
  let E (n : ℤ) : K₁.X n ≅ K₂.X n := if hn : ∃ k : ℕ, e.f k = n then
    F.mapIso (K.extendXIso e hn.choose_spec) ≪≫ (FK.extendXIso e hn.choose_spec).symm
    else (z n hn).1.iso (z n hn).2
  refine HomologicalComplex.Hom.isoOfComponents E ?_
  intro i j hij
  by_cases hi : ∃ k : ℕ, e.f k = i
  · by_cases hj : ∃ k : ℕ, e.f k = j
    · have hdi := K.extend_d_eq e hi.choose_spec hj.choose_spec
      have hdj := FK.extend_d_eq e hi.choose_spec hj.choose_spec
      have hi' : E i = F.mapIso (K.extendXIso e hi.choose_spec) ≪≫
          (FK.extendXIso e hi.choose_spec).symm := dif_pos hi
      have hj' : E j = F.mapIso (K.extendXIso e hj.choose_spec) ≪≫
          (FK.extendXIso e hj.choose_spec).symm := dif_pos hj
      rw [hi', hj']
      change (F.map (K.extendXIso e hi.choose_spec).hom ≫
          (FK.extendXIso e hi.choose_spec).inv) ≫ (FK.extend e).d i j =
        F.map ((K.extend e).d i j) ≫
          (F.map (K.extendXIso e hj.choose_spec).hom ≫ (FK.extendXIso e hj.choose_spec).inv)
      rw [hdi, hdj]
      let α := K.extendXIso e hi.choose_spec
      let β := K.extendXIso e hj.choose_spec
      let γ := FK.extendXIso e hi.choose_spec
      let δ := FK.extendXIso e hj.choose_spec
      change (F.map α.hom ≫ γ.inv) ≫ γ.hom ≫ F.map (K.d _ _) ≫ δ.inv =
        F.map (α.hom ≫ K.d _ _ ≫ β.inv) ≫ F.map β.hom ≫ δ.inv
      rw [F.map_comp, F.map_comp]
      erw [Category.assoc, γ.inv_hom_id_assoc, Category.assoc, Category.assoc,
        (F.mapIso β).inv_hom_id_assoc]
      rfl

    · exact (z j hj).2.eq_of_tgt _ _
  · exact (z i hi).1.eq_of_src _ _

private theorem existsComparisonMap {C : Type u} [Category C] [Abelian C]
    {K L Z : CochainComplex C ℤ} [K.IsKProjective]
    (p : K ⟶ Z) (q : L ⟶ Z) [QuasiIso p] [QuasiIso q] :
    ∃ φ : K ⟶ L, QuasiIso φ := by
  letI := HasDerivedCategory.standard C
  let H := HomotopyCategory.quotient C (.up ℤ)
  let e := DerivedCategory.quotientCompQhIso C
  let D := DerivedCategory.Q (C := C)
  haveI : IsIso (D.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso C p).2 inferInstance
  haveI : IsIso (D.map q) := (DerivedCategory.isIso_Q_map_iff_quasiIso C q).2 inferInstance
  let f := e.hom.app K ≫ D.map p ≫ inv (D.map q) ≫ e.inv.app L
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K (H.obj L)).2 f
  let φ := H.preimage g
  refine ⟨φ, (DerivedCategory.isIso_Q_map_iff_quasiIso C φ).1 ?_⟩
  have hφ : DerivedCategory.Qh.map (H.map φ) = f := by
    change DerivedCategory.Qh.map (H.map (H.preimage g)) = f
    simpa only [CategoryTheory.Functor.map_preimage] using hg
  have nat := e.hom.naturality φ
  change DerivedCategory.Qh.map (H.map φ) ≫ e.hom.app L = e.hom.app K ≫ D.map φ at nat
  have hh : D.map φ = e.inv.app K ≫ f ≫ e.hom.app L := by
    rw [← cancel_epi (e.hom.app K), Iso.hom_inv_id_app_assoc, ← nat, hφ]
  rw [hh]
  dsimp [f]
  infer_instance

private theorem flatResolutionComparison {A B : Type u} [CommRing A] [CommRing B]
    (a : A →+* B) {M : ModuleCat.{u} A} {P : CochainComplex (ModuleCat.{u} A) ℤ}
    (p : P ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M)
    (hp : QuasiIso p) (hflat : ∀ j : ℤ, Module.Flat A (P.X j))
    (hbounded : ∀ j : ℤ, 0 < j → IsZero (P.X j)) (i : ℤ) (hi : 0 ≤ i) :
    IsZero (((extend a).mapHomologicalComplex (.up ℤ)).obj P |>.homology (-i)) ↔
      IsZero (((extend a).leftDerived i.toNat).obj M) := by
  let R := projectiveResolution M
  haveI : R.cochainComplex.IsKProjective := CochainComplex.isKProjective_of_projective _ 0
  obtain ⟨φ, hφ⟩ := existsComparisonMap R.π' p
  have hC := (coneAcyclic φ).1 hφ
  have hCf (j : ℤ) : Module.Flat A ((CochainComplex.mappingCone φ).X j) := by
    haveI : Module.Flat A (R.cochainComplex.X (j + 1)) := inferInstance
    haveI := hflat j
    haveI := flatProd (R.cochainComplex.X (j + 1)) (P.X j)
    let e : (CochainComplex.mappingCone φ).X j ≅
        ModuleCat.of A (R.cochainComplex.X (j + 1) × P.X j) :=
      HomologicalComplex.homotopyCofiber.XIsoBiprod φ j (j + 1) rfl ≪≫
        ModuleCat.biprodIsoProd _ _
    exact Module.Flat.of_linearEquiv e.toLinearEquiv
  have hCb (j : ℤ) (hj : 0 < j) : IsZero ((CochainComplex.mappingCone φ).X j) :=
    (CochainComplex.mappingCone.isZero_X_iff φ j).2
      ⟨R.cochainComplex.isZero_of_isStrictlyLE 0 _ (by omega), hbounded j hj⟩
  let E := extend a
  let Φ := (E.mapHomologicalComplex (.up ℤ)).map φ
  have hΦ : QuasiIso Φ := by
    apply (coneAcyclic Φ).2
    intro j
    exact (extendAcyclic a _ hC hCf hCb j).of_iso
      (CochainComplex.mappingCone.mapHomologicalComplexIso φ E)
  haveI : IsIso (HomologicalComplex.homologyMap Φ (-i)) :=
    (quasiIsoAt_iff_isIso_homologyMap Φ (-i)).1 inferInstance
  let L := (E.mapHomologicalComplex (.down ℕ)).obj R.complex
  have hi' : ComplexShape.embeddingDownNat.f i.toNat = -i := by
    simp [Int.toNat_of_nonneg hi]
  let e : (((E.mapHomologicalComplex (.up ℤ)).obj P).homology (-i)) ≅
      (E.leftDerived i.toNat).obj M :=
    (asIso (HomologicalComplex.homologyMap Φ (-i))).symm ≪≫
      HomologicalComplex.homologyMapIso (mapExtendIso E R.complex) (-i) ≪≫
      L.extendHomologyIso ComplexShape.embeddingDownNat hi' ≪≫
      (R.isoLeftDerivedObj E i.toNat).symm
  exact e.isZero_iff

private def moduleGerm {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u}) (x : T)
    (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))
    (U : Opens T) (hx : x ∈ U) :
    M.obj (op U) ⟶ (ModuleCat.restrictScalars (R.germ U x hx).hom).obj
      ((presheafModuleStalk R x).obj M) :=
  ModuleCat.ofHom
    (X := M.obj (op U))
    (Y := (ModuleCat.restrictScalars (R.germ U x hx).hom).obj ((presheafModuleStalk R x).obj M))
    { (TopCat.Presheaf.germ M.presheaf U x hx).hom with
      map_smul' := M.germ_smul x U hx }

private def stalkLiftCocone {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u}) (x : T)
    (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))
    (N : ModuleCat.{u} (R.stalk x))
    (s : ∀ (U : Opens T) (hx : x ∈ U), M.obj (op U) ⟶
      (ModuleCat.restrictScalars (R.germ U x hx).hom).obj N)
    (hs : ∀ {U V : Opens T} (i : U ⟶ V) (hx : x ∈ U) (m : M.obj (op V)),
      s U hx (M.map i.op m) = s V (i.le hx) m) :
    Cocone ((OpenNhds.inclusion x).op ⋙ M.presheaf) :=
    { pt := AddCommGrpCat.of N
      ι :=
        { app := fun U => AddCommGrpCat.ofHom (s U.unop.1 U.unop.2).hom.toAddMonoidHom
          naturality := by
            intro U V f
            ext m
            exact hs ((OpenNhds.inclusion x).map f.unop) V.unop.2 m } }

private def stalkLiftAb {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u}) (x : T)
    (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))
    (N : ModuleCat.{u} (R.stalk x))
    (s : ∀ (U : Opens T) (hx : x ∈ U), M.obj (op U) ⟶
      (ModuleCat.restrictScalars (R.germ U x hx).hom).obj N)
    (hs : ∀ {U V : Opens T} (i : U ⟶ V) (hx : x ∈ U) (m : M.obj (op V)),
      s U hx (M.map i.op m) = s V (i.le hx) m) :
    TopCat.Presheaf.stalk M.presheaf x ⟶ AddCommGrpCat.of N :=
  colimit.desc _ (stalkLiftCocone R x M N s hs)

private theorem stalkLiftAb_germ {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u}) (x : T)
    (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))
    (N : ModuleCat.{u} (R.stalk x))
    (s : ∀ (U : Opens T) (hx : x ∈ U), M.obj (op U) ⟶
      (ModuleCat.restrictScalars (R.germ U x hx).hom).obj N)
    (hs : ∀ {U V : Opens T} (i : U ⟶ V) (hx : x ∈ U) (m : M.obj (op V)),
      s U hx (M.map i.op m) = s V (i.le hx) m)
    (U : Opens T) (hx : x ∈ U) (m : M.obj (op U)) :
    stalkLiftAb R x M N s hs (TopCat.Presheaf.germ M.presheaf U x hx m) = s U hx m := by
  let j : (OpenNhds x)ᵒᵖ := op ⟨U, hx⟩
  let c := stalkLiftCocone R x M N s hs
  exact CategoryTheory.congr_fun (colimit.ι_desc c j) m

private def stalkLinearize {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u}) (x : T)
    (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))
    (N : ModuleCat.{u} (R.stalk x)) (g : TopCat.Presheaf.stalk M.presheaf x ⟶ AddCommGrpCat.of N)
    (hg : ∀ (U : Opens T) (hx : x ∈ U) (r : R.obj (op U)) (m : M.obj (op U)),
      g (TopCat.Presheaf.germ M.presheaf U x hx (r • m)) = R.germ U x hx r • g (TopCat.Presheaf.germ M.presheaf U x hx m)) :
    (presheafModuleStalk R x).obj M ⟶ N :=
  ModuleCat.ofHom (X := (presheafModuleStalk R x).obj M) (Y := N)
    { g.hom with
      map_smul' := by
        intro a m
        obtain ⟨U, hx, r, rfl⟩ := R.exists_germ_eq a
        obtain ⟨V, hVU, hxV, b, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq M.presheaf m hx
        change g (R.germ U x hx r • TopCat.Presheaf.germ M.presheaf V x hxV b) = _
        erw [← R.germ_res_apply (homOfLE hVU) x hxV r, ← M.germ_smul x V hxV]
        exact hg V hxV _ b }

private def stalkLift {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u}) (x : T)
    (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))
    (N : ModuleCat.{u} (R.stalk x))
    (s : ∀ (U : Opens T) (hx : x ∈ U), M.obj (op U) ⟶
      (ModuleCat.restrictScalars (R.germ U x hx).hom).obj N)
    (hs : ∀ {U V : Opens T} (i : U ⟶ V) (hx : x ∈ U) (m : M.obj (op V)),
      s U hx (M.map i.op m) = s V (i.le hx) m) :
    (presheafModuleStalk R x).obj M ⟶ N :=
  stalkLinearize R x M N (stalkLiftAb R x M N s hs) (by
    intro U hx r m
    rw [stalkLiftAb_germ, stalkLiftAb_germ]
    exact (s U hx).hom.map_smul r m)

private theorem stalkLift_germ {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u}) (x : T)
    (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))
    (N : ModuleCat.{u} (R.stalk x))
    (s : ∀ (U : Opens T) (hx : x ∈ U), M.obj (op U) ⟶
      (ModuleCat.restrictScalars (R.germ U x hx).hom).obj N)
    (hs : ∀ {U V : Opens T} (i : U ⟶ V) (hx : x ∈ U) (m : M.obj (op V)),
      s U hx (M.map i.op m) = s V (i.le hx) m)
    (U : Opens T) (hx : x ∈ U) (m : M.obj (op U)) :
    stalkLift R x M N s hs (moduleGerm R x M U hx m) = s U hx m :=
  stalkLiftAb_germ R x M N s hs U hx m

private abbrev freeP {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u})
    (F : T.Presheaf (Type u)) :=
  PresheafOfModules.freeObj (R := R ⋙ forget₂ CommRingCat RingCat) F

private abbrev freeN {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u})
    (x : T) (F : T.Presheaf (Type u)) :=
  (ModuleCat.free (R.stalk x)).obj (F.stalk x)

private def freeSection {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u})
    (x : T) (F : T.Presheaf (Type u)) (U : Opens T) (hx : x ∈ U) :
    (freeP R F).obj (op U) ⟶
      (ModuleCat.restrictScalars (R.germ U x hx).hom).obj (freeN R x F) :=
  ModuleCat.freeDesc (↾fun v => ModuleCat.freeMk (F.germ U x hx v))

private theorem freeSection_mk {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u})
    (x : T) (F : T.Presheaf (Type u)) (U : Opens T) (hx : x ∈ U) (v : F.obj (op U)) :
    freeSection R x F U hx (ModuleCat.freeMk (R := R.obj (op U)) v) =
      ModuleCat.freeMk (R := R.stalk x) (F.germ U x hx v) := by
  let A := (R ⋙ forget₂ CommRingCat RingCat).obj (op U)
  let N := (ModuleCat.restrictScalars (R.germ U x hx).hom).obj (freeN R x F)
  let η : F.obj (op U) ⟶ (forget (ModuleCat A)).obj N :=
    ↾fun a => ModuleCat.freeMk (R := R.stalk x) (F.germ U x hx a)
  change ModuleCat.freeDesc (R := A) (M := N) η (ModuleCat.freeMk (R := A) v) = η v
  exact ModuleCat.freeDesc_apply (R := A) (M := N) η v

set_option maxHeartbeats 300000 in
private theorem freeSection_natural {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u})
    (x : T) (F : T.Presheaf (Type u)) {U V : Opens T} (i : U ⟶ V) (hx : x ∈ U)
    (b : (freeP R F).obj (op V)) :
    freeSection R x F U hx ((freeP R F).map i.op b) =
      freeSection R x F V (i.le hx) b := by
  let P := freeP R F
  let N := freeN R x F
  let s := freeSection R x F
  let A := (R ⋙ forget₂ CommRingCat RingCat).obj (op V)
  let B := (R ⋙ forget₂ CommRingCat RingCat).obj (op U)
  let a : A →+* B := (R.map i.op).hom
  let g : B →+* R.stalk x := (R.germ U x hx).hom
  let h : A →+* R.stalk x := (R.germ V x (i.le hx)).hom
  have hcomp : h = g.comp a := by
    ext r
    exact (R.germ_res_apply i x hx r).symm
  let e := ModuleCat.restrictScalarsComp'App a g h hcomp N
  let q := P.map i.op ≫ (ModuleCat.restrictScalars a).map (s U hx) ≫ e.inv
  have heq : q = s V (i.le hx) := by
    apply ModuleCat.free_hom_ext
    intro v
    change s U hx (P.map i.op (ModuleCat.freeMk v)) = s V (i.le hx) (ModuleCat.freeMk v)
    have hm : P.map i.op (ModuleCat.freeMk v) = ModuleCat.freeMk (F.map i.op v) :=
      ModuleCat.freeDesc_apply _ _
    erw [hm]
    exact (freeSection_mk R x F U hx _).trans
      ((congrArg ModuleCat.freeMk (F.germ_res_apply i x hx v)).trans
        (freeSection_mk R x F V (i.le hx) v).symm)
  have hh := congrArg (fun (k : P.obj (op V) ⟶
      (ModuleCat.restrictScalars h).obj N) => k b) heq
  exact hh

private def freeStalkTo {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u})
    (x : T) (F : T.Presheaf (Type u)) :
    (presheafModuleStalk R x).obj (freeP R F) ⟶ freeN R x F :=
  stalkLift R x (freeP R F) (freeN R x F) (freeSection R x F) (freeSection_natural R x F)

private theorem freeStalkTo_germ {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u})
    (x : T) (F : T.Presheaf (Type u)) (V : Opens T) (hx : x ∈ V)
    (m : (freeP R F).obj (op V)) :
    freeStalkTo R x F (moduleGerm R x (freeP R F) V hx m) = freeSection R x F V hx m :=
  stalkLift_germ R x (freeP R F) (freeN R x F) (freeSection R x F)
    (freeSection_natural R x F) V hx m

private def freeStalkCocone {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u})
    (x : T) (F : T.Presheaf (Type u)) : Cocone ((OpenNhds.inclusion x).op ⋙ F) := by
  let P := freeP R F
  let U := (OpenNhds.inclusion x).op
  let H := U ⋙ P.presheaf
  exact
    { pt := ↑(TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) P.presheaf x)
      ι := Functor.whiskerLeft U (PresheafOfModules.freeAdjunctionUnit _ F) ≫
        ((forget AddCommGrpCat.{u}).mapCocone (colimit.cocone H)).ι }

private def freeStalkFrom {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u})
    (x : T) (F : T.Presheaf (Type u)) :
    freeN R x F ⟶ (presheafModuleStalk R x).obj (freeP R F) :=
  ModuleCat.freeDesc (colimit.desc _ (freeStalkCocone R x F))

private theorem freeStalkFrom_germ {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u})
    (x : T) (F : T.Presheaf (Type u)) (V : Opens T) (hx : x ∈ V) (v : F.obj (op V)) :
    freeStalkFrom R x F (ModuleCat.freeMk (F.germ V x hx v)) =
      moduleGerm R x (freeP R F) V hx (ModuleCat.freeMk v) := by
  dsimp only [freeStalkFrom]
  erw [ModuleCat.freeDesc_apply]
  exact CategoryTheory.congr_fun
    (colimit.ι_desc (freeStalkCocone R x F) (op (⟨V, hx⟩ : OpenNhds x))) v

set_option maxHeartbeats 350000 in
private def stalkFreeIso {T : TopCat.{u}} (R : T.Presheaf CommRingCat.{u}) (x : T)
    (F : T.Presheaf (Type u)) :
    (presheafModuleStalk R x).obj (freeP R F) ≅ freeN R x F := by
  let P := freeP R F
  let N := freeN R x F
  let s := freeSection R x F
  let α := freeStalkFrom R x F
  let β := freeStalkTo R x F
  refine ⟨β, α, ?_, ?_⟩
  · ext b
    change α (β b) = b
    obtain ⟨V, hx, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq P.presheaf b
    change α (freeStalkTo R x F (moduleGerm R x P V hx m)) = moduleGerm R x P V hx m
    erw [freeStalkTo_germ]
    let α' := (ModuleCat.restrictScalars (R.germ V x hx).hom).map α
    have h : s V hx ≫ α' = moduleGerm R x P V hx := by
      apply ModuleCat.free_hom_ext
      intro v
      change α (s V hx (ModuleCat.freeMk v)) = moduleGerm R x P V hx (ModuleCat.freeMk v)
      exact (congrArg (fun b : N => α b) (freeSection_mk R x F V hx v)).trans
        (freeStalkFrom_germ R x F V hx v)
    change α' (s V hx m) = moduleGerm R x P V hx m
    exact congrArg (fun (k : P.obj (op V) ⟶
      (ModuleCat.restrictScalars (R.germ V x hx).hom).obj ((presheafModuleStalk R x).obj P)) => k m) h
  · apply ModuleCat.free_hom_ext
    intro b
    obtain ⟨V, hx, v, rfl⟩ := F.exists_germ_eq b
    change freeStalkTo R x F (freeStalkFrom R x F (ModuleCat.freeMk (F.germ V x hx v))) =
      ModuleCat.freeMk (F.germ V x hx v)
    erw [freeStalkFrom_germ, freeStalkTo_germ]
    exact freeSection_mk R x F V hx v

private theorem sheafificationFreeFlat {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u})
    (F : T.Presheaf (Type u)) :
    FlatSheaf ((PresheafOfModules.sheafification (𝟙 (ringSheaf R).obj)).obj
      ((PresheafOfModules.free (ringSheaf R).obj).obj F)) := by
  intro x
  let A := ringSheaf R
  let P := (PresheafOfModules.free A.obj).obj F
  let D := PresheafOfModules.sheafification (𝟙 A.obj)
  let adj : D ⊣ SheafOfModules.forget A := PresheafOfModules.sheafificationAdjunction (𝟙 A.obj)
  let G := presheafModuleStalk R.presheaf x
  let g := G.map (adj.unit.app P)
  let O := forget₂ (ModuleCat.{u} (R.presheaf.stalk x)) AddCommGrpCat.{u}
  haveI : IsIso (O.map g) := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x _ P.presheaf
  haveI : IsIso g := isIso_of_reflects_iso g O
  let e := (asIso g).symm ≪≫ stalkFreeIso R.presheaf x F
  change Module.Flat (R.presheaf.stalk x) (G.obj ((D ⋙ SheafOfModules.forget A).obj P))
  exact Module.Flat.of_linearEquiv e.toLinearEquiv

private def flatCover {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) :
    CategoryTheory.Abelian.LeftResolution (ObjectProperty.ι (C := Modules R) FlatSheaf) := by
  let A := ringSheaf R
  let G := SheafOfModules.forget A
  let D := PresheafOfModules.sheafification (𝟙 A.obj)
  let U := PresheafOfModules.toPresheaf A.obj ⋙ (Functor.whiskeringRight _ _ _).obj
    (forget AddCommGrpCat.{u})
  let B := PresheafOfModules.free A.obj
  let L := G ⋙ U ⋙ B ⋙ D
  let adj₁ : B ⊣ U := PresheafOfModules.freeAdjunction _
  let adj₂ : D ⊣ G := PresheafOfModules.sheafificationAdjunction (𝟙 A.obj)
  haveI : D.IsLeftAdjoint := adj₂.isLeftAdjoint
  let e : ∀ P : PresheafOfModules.{u} A.obj, Epi (adj₁.counit.app P) := fun P => by
    apply PresheafOfModules.epi_of_surjective
    intro V m
    refine ⟨ModuleCat.freeMk m, ?_⟩
    change (PresheafOfModules.freeObjDesc (𝟙 (P.presheaf ⋙ forget _))).app V
      (ModuleCat.freeMk m) = m
    exact ModuleCat.freeDesc_apply _ _
  refine
    { F := ObjectProperty.lift _ L (fun M => sheafificationFreeFlat R ((G ⋙ U).obj M))
      π := (adj₁.comp adj₂).counit
      epi_π_app := fun M => ?_ }
  haveI := e (G.obj M)
  change Epi (D.map (adj₁.counit.app (G.obj M)) ≫ adj₂.counit.app M)
  exact epi_comp _ _

private theorem flatIso {T : TopCat.{u}} {R : T.Sheaf CommRingCat.{u}}
    {M N : Modules R} (e : M ≅ N) (h : FlatSheaf M) : FlatSheaf N := by
  intro x
  haveI := moduleStalkFlat x M h
  change Module.Flat (R.presheaf.stalk x) ((moduleStalk R x).obj N)
  exact Module.Flat.of_linearEquiv ((moduleStalk R x).mapIso e.symm).toLinearEquiv

private theorem existsFlatResolution {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u})
    (M : Modules R) :
    ∃ (P : CochainComplex (Modules R) ℤ)
      (p : P ⟶ (CochainComplex.singleFunctor (Modules R) 0).obj M),
      QuasiIso p ∧ (∀ j : ℤ, FlatSheaf (P.X j)) ∧
        (∀ j : ℤ, 0 < j → IsZero (P.X j)) := by
  let L := flatCover R
  let t := ObjectProperty.ι (C := Modules R) FlatSheaf
  let K := (t.mapHomologicalComplex (.down ℕ)).obj (L.chainComplex M)
  let π := t.map (L.chainComplexXZeroIso M).hom ≫ L.π.app M
  haveI : Epi π := epi_comp _ _
  have hd : K.d 1 0 = t.map (L.chainComplexXOneIso M).hom ≫
      L.π.app (kernel (L.π.app M)) ≫ kernel.ι _ ≫ t.map (L.chainComplexXZeroIso M).inv :=
    L.map_chainComplex_d_1_0 M
  let E := t.mapIso (L.chainComplexXZeroIso M)
  let a := t.map (L.chainComplexXOneIso M).hom
  let b := L.π.app (kernel (L.π.app M))
  let c := kernel.ι (L.π.app M)
  have he : K.d 1 0 ≫ E.hom = a ≫ b ≫ c := by
    erw [hd]
    change (a ≫ b ≫ c ≫ E.inv) ≫ E.hom = a ≫ b ≫ c
    erw [Category.assoc a (b ≫ c ≫ E.inv) E.hom,
      Category.assoc b (c ≫ E.inv) E.hom, Category.assoc c E.inv E.hom,
      E.inv_hom_id, Category.comp_id]
  have hπ : K.d 1 0 ≫ π = 0 := by
    change K.d 1 0 ≫ E.hom ≫ L.π.app M = 0
    erw [← Category.assoc (K.d 1 0) E.hom (L.π.app M), he,
      Category.assoc a (b ≫ c) (L.π.app M),
      Category.assoc b c (L.π.app M)]
    change a ≫ b ≫ kernel.ι (L.π.app M) ≫ L.π.app M = 0
    erw [kernel.condition, Limits.comp_zero]
  let q := (ChainComplex.toSingle₀Equiv K M).symm ⟨π, hπ⟩
  have hq : QuasiIso q := ⟨fun n => by
    cases n with
    | succ n =>
      exact (quasiIsoAt_iff_exactAt' q (n + 1) (ChainComplex.exactAt_succ_single_obj _ _)).2
        (L.exactAt_map_chainComplex_succ M n)
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · change (ShortComplex.mk _ _ hπ).Exact ∧ Epi π
        refine ⟨?_, inferInstance⟩
        let S := ShortComplex.mk (kernel.ι (L.π.app M)) (L.π.app M) (kernel.condition _)
        let α : ShortComplex.mk _ _ hπ ⟶ S :=
          { τ₁ := t.map (L.chainComplexXOneIso M).hom ≫ L.π.app _
            τ₂ := t.map (L.chainComplexXZeroIso M).hom
            τ₃ := 𝟙 _
            comm₁₂ := (Category.assoc a b c).trans he.symm
            comm₂₃ := (Category.comp_id π).symm }
        haveI : Epi α.τ₁ := epi_comp (t.map (L.chainComplexXOneIso M).hom) (L.π.app _)
        haveI : IsIso α.τ₂ := inferInstanceAs (IsIso E.hom)
        haveI : Mono α.τ₃ := inferInstanceAs (Mono (𝟙 M))
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).2
          (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _))
      all_goals first | rfl | exact K.shape _ _ (by simp)⟩
  let e := ComplexShape.embeddingDownNat
  let P := K.extend e
  let j := HomologicalComplex.extendSingleIso (C := Modules R) e M 0 0 rfl
  let p := HomologicalComplex.extendMap q e ≫ j.hom
  haveI : QuasiIso (HomologicalComplex.extendMap q e) :=
    (HomologicalComplex.quasiIso_extendMap_iff q e).2 hq
  haveI : QuasiIso j.hom := inferInstance
  refine ⟨P, p, inferInstanceAs (QuasiIso (HomologicalComplex.extendMap q e ≫ j.hom)), ?_, ?_⟩
  · intro n
    by_cases hn : n ≤ 0
    · have hh : e.f (-n).toNat = n := by simp [e, Int.toNat_of_nonneg (by omega : 0 ≤ -n)]
      exact flatIso (K.extendXIso e hh).symm ((L.chainComplex M).X (-n).toNat).2
    · have hz : IsZero (P.X n) :=
        K.isZero_extend_X e n (fun j hj => by simp [e] at hj; omega)
      intro x
      letI := moduleStalkAdditive R x
      have hz' := (moduleStalk R x).map_isZero hz
      letI := ModuleCat.isZero_iff_subsingleton.1 hz'
      letI : Module.Free (R.presheaf.stalk x) ((moduleStalk R x).obj (P.X n)) :=
        Module.Free.of_subsingleton _ _
      exact inferInstanceAs (Module.Flat (R.presheaf.stalk x) ((moduleStalk R x).obj (P.X n)))
  · intro j hj
    exact K.isZero_extend_X e j (fun n hn => by simp [e] at hn; omega)

private theorem isZero_of_faithful {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D)
    [F.Faithful] [F.PreservesZeroMorphisms] {M : C} (h : IsZero (F.obj M)) :
    IsZero M := by
  apply (IsZero.iff_id_eq_zero M).2
  apply F.map_injective
  rw [F.map_id, F.map_zero]
  exact h.eq_of_src _ _

private theorem isZero_iff_abStalk {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (M : Modules R) :
    IsZero M ↔ ∀ x : T, IsZero ((abStalk R x).obj M) := by
  refine ⟨fun h x => (abStalk R x).map_isZero h, fun h => ?_⟩
  apply isZero_of_faithful (SheafOfModules.toSheaf (ringSheaf R))
  exact (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).2 h

private abbrev localRing {Y : Scheme.{u}} (y : Y) := Y.presheaf.stalk y

private abbrev stalkExtension {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    ModuleCat.{u} (localRing (f x)) ⥤ ModuleCat.{u} (localRing x) :=
  extend (f.stalkMap x).hom

private def uniformStalkBound {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ n : ℤ, 0 ≤ n ∧ ∀ (x : X) (M : ModuleCat.{u} (localRing (f x))) (i : ℤ),
    n < i → IsZero (((stalkExtension f x).leftDerived i.toNat).obj M)

private structure StalkPresentation {X Y : Scheme.{u}} (f : X ⟶ Y)
    {T : TopCat.{u}} {R : T.Sheaf CommRingCat.{u}} {S : X.toTopCat.Sheaf CommRingCat.{u}}
    (F : Modules R ⥤ Modules S) where
  source (x : X) : Modules R ⥤ ModuleCat.{u} (localRing (f x))
  additive (x : X) : (source x).Additive
  exact (x : X) : letI := additive x; (source x).PreservesHomology
  flat (x : X) (M : Modules R) : FlatSheaf M → Module.Flat (localRing (f x)) ((source x).obj M)
  realized (x : X) (N : ModuleCat.{u} (localRing (f x))) :
    ∃ M : Modules R, Nonempty ((source x).obj M ≅ N)
  compare (x : X) :
    F ⋙ abStalk S x ≅ source x ⋙ stalkExtension f x ⋙ forget₂ _ AddCommGrpCat.{u}

private theorem presentation_iff {X Y : Scheme.{u}} (f : X ⟶ Y)
    {T : TopCat.{u}} {R : T.Sheaf CommRingCat.{u}} {S : X.toTopCat.Sheaf CommRingCat.{u}}
    (F : Modules R ⥤ Modules S) [F.Additive] (H : StalkPresentation f F) :
    HasFiniteLeftDerivedDimension F ↔ uniformStalkBound f := by
  let U (x : X) := H.source x
  letI (x : X) : (U x).Additive := H.additive x
  letI (x : X) : (U x).PreservesHomology := H.exact x
  let D (x : X) := forget₂ (ModuleCat.{u} (localRing x)) AddCommGrpCat.{u}
  have compare {M : Modules R} {P : CochainComplex (Modules R) ℤ}
      (p : P ⟶ (CochainComplex.singleFunctor (Modules R) 0).obj M)
      (hp : QuasiIso p) (hf : ∀ j : ℤ, FlatSheaf (P.X j))
      (hb : ∀ j : ℤ, 0 < j → IsZero (P.X j)) (i : ℤ) (hi : 0 ≤ i) (x : X) :
      IsZero ((abStalk S x).obj (((F.mapHomologicalComplex (.up ℤ)).obj P).homology (-i))) ↔
        IsZero (((stalkExtension f x).leftDerived i.toNat).obj ((U x).obj M)) := by
    let c := ComplexShape.up ℤ
    let P' := ((U x).mapHomologicalComplex c).obj P
    have hp' : QuasiIso ((U x).mapHomologicalComplex c |>.map p) := inferInstance
    let p' : P' ⟶ (CochainComplex.singleFunctor _ 0).obj ((U x).obj M) :=
      ((U x).mapHomologicalComplex c).map p ≫
        ((U x).mapCochainComplexSingleFunctor 0).hom.app M
    have hq' : QuasiIso p' := inferInstance
    let Q := ((stalkExtension f x).mapHomologicalComplex c).obj P'
    let e :
        ((abStalk S x).mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj P) ≅
          ((D x).mapHomologicalComplex c).obj Q :=
      (Functor.mapHomologicalComplexCompIso (H.compare x) c).app P ≪≫
        (Functor.mapHomologicalComplexCompIso
          (Iso.refl (U x ⋙ stalkExtension f x ⋙ D x)) c).symm.app P ≪≫
        (Functor.mapHomologicalComplexCompIso
          (Iso.refl (stalkExtension f x ⋙ D x)) c).symm.app P'
    let e' : (abStalk S x).obj (((F.mapHomologicalComplex c).obj P).homology (-i)) ≅
        (D x).obj (Q.homology (-i)) :=
      ((((F.mapHomologicalComplex c).obj P).sc (-i)).mapHomologyIso (abStalk S x)).symm ≪≫
        HomologicalComplex.homologyMapIso e (-i) ≪≫
        (Q.sc (-i)).mapHomologyIso (D x)
    have hD : IsZero ((D x).obj (Q.homology (-i))) ↔ IsZero (Q.homology (-i)) :=
      ⟨isZero_of_faithful (D x), (D x).map_isZero⟩
    exact (⟨fun h => h.of_iso e'.symm, fun h => h.of_iso e'⟩ :
      IsZero _ ↔ IsZero ((D x).obj (Q.homology (-i)))).trans
        (hD.trans (flatResolutionComparison (f.stalkMap x).hom p' hq'
          (fun j => H.flat x _ (hf j)) (fun j hj => (U x).map_isZero (hb j hj)) i hi))
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨n, hn, fun x N i hi => ?_⟩
    obtain ⟨M, ⟨e⟩⟩ := H.realized x N
    obtain ⟨P, p, hp, hf, hb, hz⟩ := h M
    have h' := (compare p hp hf hb i (hn.trans hi.le) x).1
      ((abStalk S x).map_isZero (hz i hi))
    exact h'.of_iso (((stalkExtension f x).leftDerived i.toNat).mapIso e).symm
  · rintro ⟨n, hn, h⟩
    refine ⟨n, hn, fun M => ?_⟩
    obtain ⟨P, p, hp, hf, hb⟩ := existsFlatResolution R M
    refine ⟨P, p, hp, hf, hb, fun i hi => (isZero_iff_abStalk S _).2 (fun x => ?_)⟩
    exact (compare p hp hf hb i (hn.trans hi.le) x).2 (h x ((U x).obj M) i hi)

open TopCat
open StalkSkyscraperPresheafAdjunctionAuxs

private abbrev skyAb {T : TopCat.{u}} (x : T) (A : AddCommGrpCat.{u}) :
    T.Presheaf AddCommGrpCat.{u} := by
  classical
  exact skyscraperPresheaf x A

private abbrev skyFiber {T : TopCat.{u}} (x : T) (A : AddCommGrpCat.{u})
    (U : (Opens T)ᵒᵖ) (h : x ∈ U.unop) : (skyAb x A).obj U ≅ A := by
  classical
  exact eqToIso (if_pos h)

private theorem skySubsingleton {T : TopCat.{u}} (x : T) (A : AddCommGrpCat.{u})
    (U : (Opens T)ᵒᵖ) (h : x ∉ U.unop) : Subsingleton ((skyAb x A).obj U) := by
  classical
  change Subsingleton ↥(if x ∈ U.unop then A else ⊤_ AddCommGrpCat.{u})
  rw [if_neg h]
  exact (AddCommGrpCat.isZero_iff_subsingleton).1
    ((isZero_zero AddCommGrpCat.{u}).of_iso HasZeroObject.zeroIsoTerminal.symm)

private def skyAction {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T)
    (N : ModuleCat.{u} (R.presheaf.stalk x)) (U : (Opens T)ᵒᵖ) :
    Module ((ringSheaf R).obj.obj U) ((skyAb x (AddCommGrpCat.of N)).obj U) := by
  classical
  exact if h : x ∈ U.unop then
    letI : Module ((ringSheaf R).obj.obj U) N :=
      Module.compHom N (R.presheaf.germ U.unop x h).hom
    (skyFiber x (AddCommGrpCat.of N) U h).addCommGroupIsoToAddEquiv.module _
  else
    letI := skySubsingleton x (AddCommGrpCat.of N) U h
    { smul := fun _ _ => 0
      one_smul := fun _ => Subsingleton.elim _ _
      mul_smul := fun _ _ _ => Subsingleton.elim _ _
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => Subsingleton.elim _ _
      add_smul := fun _ _ _ => Subsingleton.elim _ _
      zero_smul := fun _ => rfl }

private theorem skyAction_hom {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T)
    (N : ModuleCat.{u} (R.presheaf.stalk x)) (U : (Opens T)ᵒᵖ) (h : x ∈ U.unop)
    (r : R.presheaf.obj U) (m : (skyAb x (AddCommGrpCat.of N)).obj U) :
    (skyFiber x (AddCommGrpCat.of N) U h).hom ((skyAction R x N U).smul r m) =
      R.presheaf.germ U.unop x h r • (skyFiber x (AddCommGrpCat.of N) U h).hom m := by
  classical
  unfold skyAction
  rw [dif_pos h]
  exact (skyFiber x (AddCommGrpCat.of N) U h).addCommGroupIsoToAddEquiv.apply_symm_apply _

private theorem skyFiber_map {T : TopCat.{u}} (x : T) (A : AddCommGrpCat.{u})
    {U V : (Opens T)ᵒᵖ} (i : U ⟶ V) (h : x ∈ V.unop) :
    (skyAb x A).map i ≫ (skyFiber x A V h).hom = (skyFiber x A U (i.unop.le h)).hom := by
  classical
  simp only [skyAb, skyscraperPresheaf_map, dif_pos h, skyFiber]
  change eqToHom _ ≫ eqToHom (if_pos h) = eqToHom (if_pos (i.unop.le h))
  rw [eqToHom_trans]

private def skyModule {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T)
    (N : ModuleCat.{u} (R.presheaf.stalk x)) : Modules R := by
  classical
  let A := AddCommGrpCat.of N
  let Q := skyAb x A
  letI act (U : (Opens T)ᵒᵖ) : Module ((ringSheaf R).obj.obj U) (Q.obj U) := skyAction R x N U
  refine ⟨PresheafOfModules.ofPresheaf Q ?_, (skyscraperSheaf x A).property⟩
  intro U V i r m
  by_cases h : x ∈ V.unop
  · apply (skyFiber x A V h).addCommGroupIsoToAddEquiv.injective
    have hi (a : Q.obj U) : (skyFiber x A V h).hom (Q.map i a) =
        (skyFiber x A U (i.unop.le h)).hom a :=
      CategoryTheory.congr_fun (skyFiber_map x A i h) a
    change (skyFiber x A V h).hom (Q.map i ((act U).smul r m)) =
      (skyFiber x A V h).hom ((act V).smul (((ringSheaf R).obj.map i) r) (Q.map i m))
    erw [hi, skyAction_hom, skyAction_hom, hi, R.presheaf.germ_res_apply']
  · exact (skySubsingleton x A V h).elim _ _

private theorem skyModule_smul {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T)
    (N : ModuleCat.{u} (R.presheaf.stalk x)) (U : (Opens T)ᵒᵖ) (h : x ∈ U.unop)
    (r : (ringSheaf R).obj.obj U) (m : (skyModule R x N).val.obj U) :
    (skyFiber x (AddCommGrpCat.of N) U h).hom (r • m) =
      R.presheaf.germ U.unop x h r • (skyFiber x (AddCommGrpCat.of N) U h).hom m :=
  skyAction_hom R x N U h r m

private abbrev skyFunctor {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T) :
    ModuleCat.{u} (R.presheaf.stalk x) ⥤ Modules R := by
  classical
  let F := skyscraperPresheafFunctor (C := AddCommGrpCat.{u}) x
  let B := forget₂ (ModuleCat.{u} (R.presheaf.stalk x)) AddCommGrpCat.{u}
  refine
    { obj := skyModule R x
      map := fun {M N} f => ⟨PresheafOfModules.homMk (M₁ := (skyModule R x M).val)
        (M₂ := (skyModule R x N).val) (F.map (B.map f)) ?_⟩
      map_id := ?_
      map_comp := ?_ }
  · intro U r m
    by_cases h : x ∈ U.unop
    · apply (skyFiber x (B.obj N) U h).addCommGroupIsoToAddEquiv.injective
      have he (a : (skyModule R x M).val.obj U) :
          (skyFiber x (B.obj N) U h).hom ((F.map (B.map f)).app U a) =
            f ((skyFiber x (B.obj M) U h).hom a) := by
        have e : (F.map (B.map f)).app U ≫ (skyFiber x (B.obj N) U h).hom =
            (skyFiber x (B.obj M) U h).hom ≫ B.map f := by
          simp only [F, skyscraperPresheafFunctor_map, SkyscraperPresheafFunctor.map'_app]
          erw [dif_pos h]
          change (_ ≫ _ ≫ eqToHom _) ≫ eqToHom (if_pos h) = eqToHom (if_pos h) ≫ _
          erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          rfl
        exact CategoryTheory.congr_fun e a
      let v : (skyModule R x N).val.obj U := (F.map (B.map f)).app U m
      change (skyFiber x (B.obj N) U h).hom ((F.map (B.map f)).app U (r • m)) =
        (skyFiber x (B.obj N) U h).hom (r • v)
      dsimp only [v]
      erw [he, skyModule_smul, skyModule_smul, he]
      exact f.hom.map_smul _ _
    · exact (skySubsingleton x (B.obj N) U h).elim _ _
  · intro M
    apply (SheafOfModules.forget (ringSheaf R) ⋙ PresheafOfModules.toPresheaf _).map_injective
    exact (B ⋙ F).map_id M
  · intro M N P f g
    apply (SheafOfModules.forget (ringSheaf R) ⋙ PresheafOfModules.toPresheaf _).map_injective
    exact (B ⋙ F).map_comp f g

private def skyTo {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T)
    {M : Modules R} {N : ModuleCat.{u} (R.presheaf.stalk x)}
    (f : (moduleStalk R x).obj M ⟶ N) : M ⟶ (skyFunctor R x).obj N := by
  classical
  let B := forget₂ (ModuleCat.{u} (R.presheaf.stalk x)) AddCommGrpCat.{u}
  let g := toSkyscraperPresheaf x (B.map f)
  refine ⟨PresheafOfModules.homMk (M₁ := M.val) (M₂ := (skyModule R x N).val) g ?_⟩
  intro U r m
  by_cases h : x ∈ U.unop
  · apply (skyFiber x (B.obj N) U h).addCommGroupIsoToAddEquiv.injective
    have he (a : M.val.obj U) : (skyFiber x (B.obj N) U h).hom (g.app U a) =
        f (TopCat.Presheaf.germ M.val.presheaf U.unop x h a) := by
      have e : g.app U ≫ (skyFiber x (B.obj N) U h).hom =
          TopCat.Presheaf.germ M.val.presheaf U.unop x h ≫ B.map f := by
        have hg : fromStalk x g = B.map f := fromStalk_to_skyscraper x (B.map f)
        exact (germ_fromStalk x g U.unop h).symm.trans
          (congrArg (fun k => TopCat.Presheaf.germ M.val.presheaf U.unop x h ≫ k) hg)
      exact CategoryTheory.congr_fun e a
    let v : (skyModule R x N).val.obj U := g.app U m
    change (skyFiber x (B.obj N) U h).hom (g.app U (r • m)) =
      (skyFiber x (B.obj N) U h).hom (r • v)
    dsimp only [v]
    erw [he, skyModule_smul, he, M.val.germ_smul]
    exact f.hom.map_smul _ _
  · exact (skySubsingleton x (B.obj N) U h).elim _ _

private def skyFrom {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T)
    {M : Modules R} {N : ModuleCat.{u} (R.presheaf.stalk x)}
    (f : M ⟶ (skyFunctor R x).obj N) : (moduleStalk R x).obj M ⟶ N := by
  classical
  let g : M.val.presheaf ⟶ skyAb x (AddCommGrpCat.of N) :=
    (PresheafOfModules.toPresheaf _).map f.val
  refine stalkLinearize R.presheaf x M.val N (fromStalk x g) ?_
  intro U h r m
  have he (a : M.val.obj (op U)) :
      fromStalk x g (TopCat.Presheaf.germ M.val.presheaf U x h a) =
        (skyFiber x (AddCommGrpCat.of N) (op U) h).hom (f.val.app (op U) a) :=
    CategoryTheory.congr_fun (germ_fromStalk x g U h) a
  erw [he, he, (f.val.app (op U)).hom.map_smul, skyModule_smul]

private abbrev skyForget {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) :=
  SheafOfModules.forget (ringSheaf R) ⋙ PresheafOfModules.toPresheaf (ringSheaf R).obj

private abbrev skyStalkForget {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T) :=
  forget₂ (ModuleCat.{u} (R.presheaf.stalk x)) AddCommGrpCat.{u}

private abbrev skyAbAdj {T : TopCat.{u}} (x : T) :=
  letI : ∀ U : Opens T, Decidable (x ∈ U) := fun _ => Classical.dec _
  skyscraperPresheafStalkAdjunction (C := AddCommGrpCat.{u}) x

private theorem skyFrom_forget {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T)
    {M : Modules R} {N : ModuleCat.{u} (R.presheaf.stalk x)}
    (f : M ⟶ (skyFunctor R x).obj N) :
    (skyStalkForget R x).map (skyFrom R x f) =
      ((skyAbAdj x).homEquiv ((skyForget R).obj M) ((skyStalkForget R x).obj N)).symm
        ((skyForget R).map f) := by
  classical
  let G := skyForget R
  let B := skyStalkForget R x
  change fromStalk x (G.map f) = _
  erw [Adjunction.homEquiv_counit]
  apply TopCat.Presheaf.stalk_hom_ext (G.obj M)
  intro U h
  erw [germ_fromStalk, TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  change (G.map f).app (op U) ≫ eqToHom (if_pos h) =
    (G.map f).app (op U) ≫ (skyAb x (B.obj N)).germ U x h ≫
      (skyscraperPresheafStalkOfSpecializes x (B.obj N) specializes_rfl).hom
  erw [germ_skyscraperPresheafStalkOfSpecializes_hom]
  rfl

private theorem skyTo_forget {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T)
    {M : Modules R} {N : ModuleCat.{u} (R.presheaf.stalk x)}
    (f : (moduleStalk R x).obj M ⟶ N) :
    (skyForget R).map (skyTo R x f) =
      (skyAbAdj x).homEquiv ((skyForget R).obj M) ((skyStalkForget R x).obj N)
        ((skyStalkForget R x).map f) := by
  classical
  let G := skyForget R
  let B := skyStalkForget R x
  let A := skyAbAdj x
  apply (A.homEquiv (G.obj M) (B.obj N)).symm.injective
  erw [Equiv.symm_apply_apply, ← skyFrom_forget R x (skyTo R x f)]
  exact fromStalk_to_skyscraper x (B.map f)

private def skyHomEquiv {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T)
    (M : Modules R) (N : ModuleCat.{u} (R.presheaf.stalk x)) :
    ((moduleStalk R x).obj M ⟶ N) ≃ (M ⟶ (skyFunctor R x).obj N) where
  toFun := skyTo R x
  invFun := skyFrom R x
  left_inv f := by
    apply (skyStalkForget R x).map_injective
    erw [skyFrom_forget R x (skyTo R x f), skyTo_forget R x f, Equiv.symm_apply_apply]
  right_inv f := by
    apply (skyForget R).map_injective
    erw [skyTo_forget R x (skyFrom R x f), skyFrom_forget R x f, Equiv.apply_symm_apply]

private theorem skyFrom_natural {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T)
    {M₁ M₂ : Modules R} {N : ModuleCat.{u} (R.presheaf.stalk x)}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ (skyFunctor R x).obj N) :
    skyFrom R x (f ≫ g) = (moduleStalk R x).map f ≫ skyFrom R x g := by
  let B := skyStalkForget R x
  let G := skyForget R
  apply B.map_injective
  erw [B.map_comp, skyFrom_forget R x (f ≫ g), skyFrom_forget R x g, G.map_comp]
  exact (skyAbAdj x).homEquiv_naturality_left_symm (G.map f) (G.map g)

private theorem skyTo_natural {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T)
    {M : Modules R} {N₁ N₂ : ModuleCat.{u} (R.presheaf.stalk x)}
    (f : (moduleStalk R x).obj M ⟶ N₁) (g : N₁ ⟶ N₂) :
    skyTo R x (f ≫ g) = skyTo R x f ≫ (skyFunctor R x).map g := by
  let B := skyStalkForget R x
  let G := skyForget R
  apply G.map_injective
  erw [G.map_comp, skyTo_forget R x (f ≫ g), skyTo_forget R x f, B.map_comp]
  exact (skyAbAdj x).homEquiv_naturality_right (B.map f) (B.map g)

private def skyAdj {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T) :
    moduleStalk R x ⊣ skyFunctor R x :=
  Adjunction.mkOfHomEquiv
    { homEquiv := skyHomEquiv R x
      homEquiv_naturality_left_symm := skyFrom_natural R x
      homEquiv_naturality_right := skyTo_natural R x }

private theorem skyRealized {T : TopCat.{u}} (R : T.Sheaf CommRingCat.{u}) (x : T)
    (N : ModuleCat.{u} (R.presheaf.stalk x)) :
    ∃ M : Modules R, Nonempty ((moduleStalk R x).obj M ≅ N) := by
  classical
  let M := (skyFunctor R x).obj N
  let B := forget₂ (ModuleCat.{u} (R.presheaf.stalk x)) AddCommGrpCat.{u}
  let g := skyFrom R x (𝟙 M)
  let A := AddCommGrpCat.of N
  let e := skyscraperPresheafStalkOfSpecializes x A (specializes_rfl : x ⤳ x)
  have h : B.map g = e.hom := by
    apply TopCat.Presheaf.stalk_hom_ext (skyAb x A)
    intro U hU
    change (skyAb x A).germ U x hU ≫ fromStalk x (𝟙 (skyAb x A)) =
      (skyAb x A).germ U x hU ≫ e.hom
    erw [germ_fromStalk, NatTrans.id_app, Category.id_comp]
  haveI : IsIso (B.map g) := h ▸ inferInstanceAs (IsIso e.hom)
  haveI : IsIso g := isIso_of_reflects_iso g B
  exact ⟨M, ⟨asIso g⟩⟩

private def ringMapForModules {X Y : TopCat.{u}} (k : X ⟶ Y)
    {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
    (φ : R ⟶ (TopCat.Sheaf.pushforward CommRingCat k).obj S) :
    ringSheaf R ⟶ ((Opens.map k).sheafPushforwardContinuous RingCat _ _).obj (ringSheaf S) :=
  ObjectProperty.homMk (Functor.whiskerRight φ.hom (forget₂ CommRingCat RingCat))

private instance ringPushforwardRight {X Y : TopCat.{u}} (k : X ⟶ Y)
    {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
    (φ : R ⟶ (TopCat.Sheaf.pushforward CommRingCat k).obj S) :
    (SheafOfModules.pushforward.{u} (F := Opens.map k) (ringMapForModules k φ)).IsRightAdjoint :=
  modulePushforwardIsRightAdjoint (F := Opens.map k)
    (R := ringSheaf R) (A := ringSheaf S) (ringMapForModules k φ)

private def skyPushforwardIso {X Y : TopCat.{u}} (k : X ⟶ Y)
    {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
    (φ : R ⟶ (TopCat.Sheaf.pushforward CommRingCat k).obj S) (x : X)
    (a : R.presheaf.stalk (k x) →+* S.presheaf.stalk x)
    (ha : ∀ (U : Opens Y) (hU : k x ∈ U) (r : R.presheaf.obj (op U)),
      a (R.presheaf.germ U (k x) hU r) =
        S.presheaf.germ ((Opens.map k).obj U) x hU (φ.hom.app (op U) r)) :
    skyFunctor S x ⋙ SheafOfModules.pushforward.{u} (F := Opens.map k) (ringMapForModules k φ) ≅
      ModuleCat.restrictScalars a ⋙ skyFunctor R (k x) := by
  classical
  let F := skyFunctor S x ⋙ SheafOfModules.pushforward.{u} (F := Opens.map k) (ringMapForModules k φ)
  let G := ModuleCat.restrictScalars a ⋙ skyFunctor R (k x)
  let E (N : ModuleCat.{u} (S.presheaf.stalk x)) (U : (Opens Y)ᵒᵖ) :
      (F.obj N).val.obj U ≅ (G.obj N).val.obj U := by
    let A := AddCommGrpCat.of N
    let V := (Opens.map k).op.obj U
    let N' := (ModuleCat.restrictScalars a).obj N
    have hsmul (r : (ringSheaf R).obj.obj U) (m : (F.obj N).val.obj U) :
        (show (G.obj N).val.obj U from r • m) = (r • (show (G.obj N).val.obj U from m)) := by
      by_cases h : k x ∈ U.unop
      · apply (skyFiber (k x) A U h).addCommGroupIsoToAddEquiv.injective
        let r' : (ringSheaf S).obj.obj V := φ.hom.app U r
        change (skyFiber x A V h).hom
            (r' •
              (show (skyModule S x N).val.obj V from m)) =
          (skyFiber (k x) (AddCommGrpCat.of N') U h).hom
            (r • (show (skyModule R (k x) N').val.obj U from m))
        erw [skyModule_smul S x N V h r', skyModule_smul R (k x) N' U h r]
        change _ = a (R.presheaf.germ U.unop (k x) h r) • (skyFiber (k x) A U h).hom m
        erw [ha U.unop h r]
        rfl
      · exact (skySubsingleton (k x) A U h).elim _ _
    let e : (F.obj N).val.obj U ≃ₗ[(ringSheaf R).obj.obj U] (G.obj N).val.obj U :=
      { toEquiv := Equiv.refl _
        map_add' := fun _ _ => rfl
        map_smul' := hsmul }
    exact e.toModuleIso
  refine NatIso.ofComponents (fun N => (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (E N) (fun U V i => ?_))) ?_
  · ext m
    rfl
  · intro N N' f
    ext U m
    rfl

private def pullbackStalkIso {X Y : TopCat.{u}} (k : X ⟶ Y)
    {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
    (φ : R ⟶ (TopCat.Sheaf.pushforward CommRingCat k).obj S) (x : X)
    (a : R.presheaf.stalk (k x) →+* S.presheaf.stalk x)
    (ha : ∀ (U : Opens Y) (hU : k x ∈ U) (r : R.presheaf.obj (op U)),
      a (R.presheaf.germ U (k x) hU r) =
        S.presheaf.germ ((Opens.map k).obj U) x hU (φ.hom.app (op U) r)) :
    SheafOfModules.pullback.{u} (F := Opens.map k) (ringMapForModules k φ) ⋙ moduleStalk S x ≅
      moduleStalk R (k x) ⋙ ModuleCat.extendScalars a :=
  Adjunction.leftAdjointUniq
    (((SheafOfModules.pullbackPushforwardAdjunction.{u} (F := Opens.map k) (ringMapForModules k φ)).comp
      (skyAdj S x)).ofNatIsoRight (skyPushforwardIso k φ x a ha))
    ((skyAdj R (k x)).comp (ModuleCat.extendRestrictScalarsAdj a))



private def schemePresentation {X Y : Scheme.{u}} (f : X ⟶ Y) :
    StalkPresentation f (schemePullback f) where
  source x := moduleStalk Y.sheaf (f x)
  additive x := moduleStalkAdditive _ _
  exact x := moduleStalkExact _ _
  flat x M h := moduleStalkFlat (f x) M h
  realized x N := skyRealized Y.sheaf (f x) N
  compare x := by
    let φ : Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat f.base).obj X.sheaf :=
      ObjectProperty.homMk f.c
    let a := (f.stalkMap x).hom
    have ha (U : Opens Y) (hU : f x ∈ U) (r : Y.presheaf.obj (op U)) :
        a (Y.presheaf.germ U (f x) hU r) =
          X.presheaf.germ ((Opens.map f.base).obj U) x hU (φ.hom.app (op U) r) :=
      f.germ_stalkMap_apply U x hU r
    let D := forget₂ (ModuleCat.{u} (X.presheaf.stalk x)) AddCommGrpCat.{u}
    exact Functor.isoWhiskerRight (pullbackStalkIso f.base φ x a ha) D

private def inducedStalkMap {X Y : TopCat.{u}} (k : X ⟶ Y)
    {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
    (φ : R ⟶ (TopCat.Sheaf.pushforward CommRingCat k).obj S) (x : X) :
    R.presheaf.stalk (k x) ⟶ S.presheaf.stalk x :=
  (TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map φ.hom ≫
    S.presheaf.stalkPushforward CommRingCat k x

private theorem inducedStalkMap_germ {X Y : TopCat.{u}} (k : X ⟶ Y)
    {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
    (φ : R ⟶ (TopCat.Sheaf.pushforward CommRingCat k).obj S) (x : X)
    (U : Opens Y) (h : k x ∈ U) :
    R.presheaf.germ U (k x) h ≫ inducedStalkMap k φ x =
      φ.hom.app (op U) ≫ S.presheaf.germ ((Opens.map k).obj U) x h := by
  unfold inducedStalkMap
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, TopCat.Presheaf.stalkPushforward_germ]
  rfl

private theorem inducedStalkMap_germ_apply {X Y : TopCat.{u}} (k : X ⟶ Y)
    {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
    (φ : R ⟶ (TopCat.Sheaf.pushforward CommRingCat k).obj S) (x : X)
    (U : Opens Y) (h : k x ∈ U) (r : R.presheaf.obj (op U)) :
    (inducedStalkMap k φ x) (R.presheaf.germ U (k x) h r) =
      S.presheaf.germ ((Opens.map k).obj U) x h (φ.hom.app (op U) r) :=
  CategoryTheory.congr_fun (inducedStalkMap_germ k φ x U h) r

private theorem inducedStalkMap_comp {X Y : TopCat.{u}} (k : X ⟶ Y)
    {R : Y.Sheaf CommRingCat.{u}} {S S' : X.Sheaf CommRingCat.{u}}
    (φ : R ⟶ (TopCat.Sheaf.pushforward CommRingCat k).obj S) (ψ : S ⟶ S') (x : X) :
    inducedStalkMap k (φ ≫ (TopCat.Sheaf.pushforward CommRingCat k).map ψ) x =
      inducedStalkMap k φ x ≫ (TopCat.Presheaf.stalkFunctor CommRingCat x).map ψ.hom := by
  apply R.presheaf.stalk_hom_ext
  intro U h
  erw [inducedStalkMap_germ]
  change φ.hom.app (op U) ≫ ψ.hom.app (op ((Opens.map k).obj U)) ≫
      S'.presheaf.germ ((Opens.map k).obj U) x h = _
  erw [← TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map k).obj U) x h ψ.hom]
  erw [← Category.assoc (φ.hom.app (op U)) (S.presheaf.germ ((Opens.map k).obj U) x h),
    ← inducedStalkMap_germ k φ x U h, Category.assoc]

private def inverseRingStalkHom {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    Y.presheaf.stalk (f x) ⟶ (inverseImageRing f).presheaf.stalk x :=
  inducedStalkMap f.base
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.base).unit.app Y.sheaf) x

private theorem inducedStalkMap_unit_isIso {X Y : TopCat.{u}} (k : X ⟶ Y)
    (R : Y.Sheaf CommRingCat.{u}) (x : X) :
    IsIso (inducedStalkMap k
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat k).unit.app R) x) := by
  let C := CommRingCat.{u}
  let J := Opens.grothendieckTopology Y
  let K := Opens.grothendieckTopology X
  let F := Opens.map k
  let A := TopCat.Sheaf.pullbackPushforwardAdjunction C k
  letI : F.IsContinuous J K := inferInstanceAs
    ((Opens.map k).IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))
  let A' := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous F C J K
  let e := (TopCat.Sheaf.pullbackIso C k).app R
  let P := (TopCat.Presheaf.pullback C k).obj R.presheaf
  let h := (TopCat.Presheaf.stalkFunctor C x).map e.hom.hom
  haveI : IsIso e.hom.hom := inferInstanceAs (IsIso ((TopCat.Sheaf.forget C _).map e.hom))
  have hh : IsIso h := inferInstanceAs (IsIso ((TopCat.Presheaf.stalkFunctor C x).map e.hom.hom))
  have hu : A.unit.app R ≫ (TopCat.Sheaf.pushforward C k).map e.hom = A'.unit.app R :=
    Adjunction.unit_leftAdjointUniq_hom_app A A' R
  have hu' : (A'.unit.app R).hom =
      (TopCat.Presheaf.pullbackPushforwardAdjunction C k).unit.app R.presheaf ≫
        (TopCat.Presheaf.pushforward C k).map (CategoryTheory.toSheafify K P) := by
    change (sheafToPresheaf J C).map (A'.unit.app R) = _
    dsimp only [A', Functor.sheafPullbackConstruction.sheafAdjunctionContinuous]
    erw [Adjunction.map_restrictFullyFaithful_unit_app, Adjunction.comp_unit_app]
    simp only [Iso.refl_hom, NatTrans.id_app, Functor.map_id, Category.comp_id]
    rfl
  have he : inducedStalkMap k (A'.unit.app R) x =
      TopCat.Presheaf.stalkPullbackHom C k R.presheaf x ≫
        (TopCat.Presheaf.stalkFunctor C x).map (CategoryTheory.toSheafify K P) := by
    apply R.presheaf.stalk_hom_ext
    intro U hU
    erw [inducedStalkMap_germ, TopCat.Presheaf.germ_stalkPullbackHom_assoc,
      TopCat.Presheaf.stalkFunctor_map_germ, hu']
    rfl
  let g := inducedStalkMap k (A.unit.app R) x
  have hcomp : g ≫ h =
      TopCat.Presheaf.stalkPullbackHom C k R.presheaf x ≫
        (TopCat.Presheaf.stalkFunctor C x).map (CategoryTheory.toSheafify K P) := by
    dsimp only [g, h]
    erw [← inducedStalkMap_comp, hu, he]
  let d := TopCat.Presheaf.stalkPullbackHom C k R.presheaf x
  let t := (TopCat.Presheaf.stalkFunctor C x).map (CategoryTheory.toSheafify K P)
  have hd : IsIso d := inferInstanceAs (IsIso (TopCat.Presheaf.stalkPullbackIso C k R.presheaf x).hom)
  have ht : IsIso t := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x C P
  have hdt : IsIso (d ≫ t) := IsIso.comp_isIso' hd ht
  have hgh : IsIso (g ≫ h) := hcomp ▸ hdt
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ g h hh hgh

private theorem inverseRingStalkHom_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    IsIso (inverseRingStalkHom f x) :=
  inducedStalkMap_unit_isIso f.base Y.sheaf x

private def inverseRingStalkIso {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    Y.presheaf.stalk (f x) ≅ (inverseImageRing f).presheaf.stalk x := by
  haveI := inverseRingStalkHom_isIso f x
  exact asIso (inverseRingStalkHom f x)

private theorem inverseRingStalkHom_comp {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    inverseRingStalkHom f x ≫
        (TopCat.Presheaf.stalkFunctor CommRingCat x).map (structureMap f).hom = f.stalkMap x := by
  let A := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat f.base
  change inducedStalkMap f.base (A.unit.app Y.sheaf) x ≫ _ = _
  erw [← inducedStalkMap_comp f.base (A.unit.app Y.sheaf) (structureMap f) x]
  have hu : A.unit.app Y.sheaf ≫ (TopCat.Sheaf.pushforward CommRingCat f.base).map
      (structureMap f) = ObjectProperty.homMk f.c := by
    erw [← Adjunction.homEquiv_unit]
    exact (A.homEquiv Y.sheaf X.sheaf).apply_symm_apply _
  erw [hu]
  apply Y.presheaf.stalk_hom_ext
  intro U hU
  erw [inducedStalkMap_germ]

private def inverseRingEquiv {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    localRing (f x) ≃+* (inverseImageRing f).presheaf.stalk x :=
  (inverseRingStalkIso f x).commRingCatIsoToRingEquiv

private theorem restrictEquivFlat {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (M : ModuleCat.{u} B) (hM : Module.Flat B M) :
    Module.Flat A ((ModuleCat.restrictScalars e.toRingHom).obj M) := by
  letI : Algebra A B := e.toRingHom.toAlgebra
  letI : Module A M := Module.compHom M e.toRingHom
  letI : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI hAB : Module.Flat A B :=
    Module.Flat.of_linearEquiv (ModuleCat.restrictScalarsIsoOfEquiv e).toLinearEquiv
  exact Module.Flat.trans A B M

private abbrev tensorSource {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :=
  moduleStalk (inverseImageRing f) x ⋙ ModuleCat.restrictScalars (inverseRingEquiv f x).toRingHom

private theorem tensorSourceAdditive {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    (tensorSource f x).Additive := by
  letI := moduleStalkAdditive (inverseImageRing f) x
  let V := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (inverseRingEquiv f x)).functor
  letI : V.Additive := ModuleCat.restrictScalarsEquivalenceOfRingEquiv_additive _
  exact inferInstanceAs ((moduleStalk (inverseImageRing f) x ⋙ V).Additive)

private theorem tensorSourceExact {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    letI := tensorSourceAdditive f x
    (tensorSource f x).PreservesHomology := by
  let U := moduleStalk (inverseImageRing f) x
  let V := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (inverseRingEquiv f x)).functor
  haveI : U.Additive := moduleStalkAdditive _ _
  haveI : V.Additive := ModuleCat.restrictScalarsEquivalenceOfRingEquiv_additive _
  haveI : V.IsEquivalence := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv _).isEquivalence_functor
  haveI : U.PreservesHomology := moduleStalkExact _ _
  change (U ⋙ V).PreservesHomology
  haveI : (U ⋙ V).Additive := inferInstance
  apply ((U ⋙ V).exact_tfae.out 1 2).mp
  intro S hS
  change ((S.map U).map V).Exact
  exact (hS.map U).map V

private def restrictExtendEquivIso {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) : ModuleCat.restrictScalars e.toRingHom ⋙
      ModuleCat.extendScalars e.toRingHom ≅ 𝟭 (ModuleCat.{u} B) :=
  Functor.isoWhiskerLeft _
    ((ModuleCat.extendRestrictScalarsAdj e.toRingHom).leftAdjointUniq
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).symm.toAdjunction) ≪≫
      (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e).unitIso.symm

private def tensorComparison {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    tensorWithStructureSheaf f ⋙ abStalk (inverseImageRing f) x ≅
      tensorSource f x ⋙ stalkExtension f x ⋙ forget₂ _ AddCommGrpCat.{u} := by
  let R := inverseImageRing f
  let k := 𝟙 X.toTopCat
  let φ : R ⟶ (TopCat.Sheaf.pushforward CommRingCat k).obj X.sheaf :=
    ObjectProperty.homMk (structureMap f).hom
  let β := ((TopCat.Presheaf.stalkFunctor CommRingCat x).map (structureMap f).hom).hom
  let e := inverseRingEquiv f x
  have hc : β.comp e.toRingHom = (f.stalkMap x).hom :=
    congrArg CommRingCat.Hom.hom (inverseRingStalkHom_comp f x)
  have ha (U : Opens X.toTopCat) (h : k x ∈ U) (r : R.presheaf.obj (op U)) :
      β (R.presheaf.germ U (k x) h r) =
        X.presheaf.germ ((Opens.map k).obj U) x h (φ.hom.app (op U) r) :=
    TopCat.Presheaf.stalkFunctor_map_germ_apply U x h (structureMap f).hom r
  let U := moduleStalk R x
  let V := ModuleCat.restrictScalars e.toRingHom
  let D := forget₂ (ModuleCat.{u} (X.presheaf.stalk x)) AddCommGrpCat.{u}
  let L := ModuleCat.extendScalars β
  have h : V ⋙ stalkExtension f x ≅ L := by
    change V ⋙ ModuleCat.extendScalars (f.stalkMap x).hom ≅ L
    let j : (ModuleCat.extendScalars (f.stalkMap x).hom) ≅
        ModuleCat.extendScalars e.toRingHom ⋙ L :=
      hc ▸ ModuleCat.extendScalarsComp e.toRingHom β
    exact Functor.isoWhiskerLeft V j ≪≫
      (Functor.associator V (ModuleCat.extendScalars e.toRingHom) L).symm ≪≫
      Functor.isoWhiskerRight (restrictExtendEquivIso e) L ≪≫ L.leftUnitor
  exact Functor.isoWhiskerRight (pullbackStalkIso k φ x β ha) D ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft U h.symm) D

private def tensorPresentation {X Y : Scheme.{u}} (f : X ⟶ Y) :
    StalkPresentation f (tensorWithStructureSheaf f) where
  source x := tensorSource f x
  additive := tensorSourceAdditive f
  exact := tensorSourceExact f
  flat x M h := restrictEquivFlat (inverseRingEquiv f x) _ (moduleStalkFlat x M h)
  realized x N := by
    let V := ModuleCat.restrictScalarsEquivalenceOfRingEquiv (inverseRingEquiv f x)
    obtain ⟨M, ⟨e⟩⟩ := skyRealized (inverseImageRing f) x (V.inverse.obj N)
    exact ⟨M, ⟨V.functor.mapIso e ≪≫ V.counitIso.app N⟩⟩
  compare := tensorComparison f

end

end OMA.TorDimensionProof

theorem OMA.solution : type_of% @OMA.S_mo_453376.main := by
  intro X Y f
  letI := OMA.S_mo_453376.instAdditiveModulesSheafSchemePullback f
  letI := OMA.S_mo_453376.instAdditiveModulesInverseImageRingTensorWithStructureSheaf f
  exact (OMA.TorDimensionProof.presentation_iff f (R := Y.sheaf) (S := X.sheaf)
    (schemePullback f) (OMA.TorDimensionProof.schemePresentation f)).trans
    (OMA.TorDimensionProof.presentation_iff f (R := inverseImageRing f) (S := inverseImageRing f)
      (tensorWithStructureSheaf f) (OMA.TorDimensionProof.tensorPresentation f)).symm
