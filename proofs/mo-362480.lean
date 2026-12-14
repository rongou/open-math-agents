import OMAStatements.S_mo_362480

/-
Crux. For all schemes X and Y, suppose −1 ≠ 1 in Γ(X, ⊤)
and every c in Γ(X, ⊤) with c ≠ 0 satisfies c * c = 1.
For each ε in {1, −1}, let Bε be the family of ranks (0, 0) on X
with the identity quotient of the trivial rank-zero module and with
root line the structure sheaf. Use the canonical identifications of
the degree-zero determinant and the tensor square of the structure
sheaf with the structure sheaf, and let θ be multiplication by ε
under these identifications. Then for every A : Family Y 0 0 and
every f : X ⟶ Y, IsPullback f A B₁ and IsPullback f A B₋₁ imply False.
-/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct MonoidalCategory
open OMA.S_mo_362480
open Limits Opposite

universe u
variable {W X Y : Scheme.{u}}

-- Composition of the pullback witnesses, expressed through the two adjunctions.
private lemma adjunct_comp {f : X ⟶ Y} {g : W ⟶ X} {P : Y.Modules} {Q : X.Modules}
    {T : W.Modules} (a : (Scheme.Modules.pullback f).obj P ⟶ Q)
    (b : (Scheme.Modules.pullback g).obj Q ⟶ T) :
    adjunct (((Scheme.Modules.pullbackComp g f).inv.app P) ≫
      (Scheme.Modules.pullback g).map a ≫ b) =
    adjunct a ≫ (Scheme.Modules.pushforward f).map (adjunct b) ≫
      (Scheme.Modules.pushforwardComp g f).hom.app T := by
  simp only [adjunct, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
  have h := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (Scheme.Modules.pullbackPushforwardAdjunction g))
    (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f))
    (Scheme.Modules.pullbackComp g f).inv P
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at h
  rw [← Category.assoc ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).unit.app P), ← h]
  simp only [Category.assoc]
  erw [← (Scheme.Modules.pushforwardComp g f).hom.naturality_assoc
    ((Scheme.Modules.pullback g).map a)]
  erw [← (Scheme.Modules.pushforwardComp g f).hom.naturality b]
  simp only [Functor.comp_map]
  have ha := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality a
  simp only [Functor.id_map, Functor.comp_map] at ha
  have hma := congrArg (Scheme.Modules.pushforward f).map ha
  simp only [Functor.map_comp] at hma
  erw [← reassoc_of% hma]

private lemma adjunct_comp_apply {f : X ⟶ Y} {g : W ⟶ X} {P : Y.Modules}
    {Q : X.Modules} {T : W.Modules} (a : (Scheme.Modules.pullback f).obj P ⟶ Q)
    (b : (Scheme.Modules.pullback g).obj Q ⟶ T) (U : Y.Opens) (z : P.val.obj (op U)) :
    (adjunct (((Scheme.Modules.pullbackComp g f).inv.app P) ≫
      (Scheme.Modules.pullback g).map a ≫ b)).val.app (op U) z =
    (adjunct b).val.app (op (f ⁻¹ᵁ U)) ((adjunct a).val.app (op U) z) := by
  rw [adjunct_comp]
  rfl

private lemma free_zero_hom_ext {P : X.Modules} (a b : free X 0 ⟶ P) : a = b := by
  apply (P.freeHomEquiv).injective
  funext i
  exact Fin.elim0 i.down

set_option maxHeartbeats 600000 in
private lemma isPullback_comp_zero {g : W ⟶ X} {f : X ⟶ Y}
    {n : ℕ} {A : Family Y 0 n} {B : Family X 0 n} {C : Family W 0 n}
    (hf : IsPullback f A B) (hg : IsPullback g B C) :
    IsPullback (g ≫ f) A C := by
  obtain ⟨ef, lf, tf, _, htf, hwf⟩ := hf
  obtain ⟨eg, lg, tg, _, htg, hwg⟩ := hg
  let e := (Scheme.Modules.pullbackComp g f).symm.app A.E ≪≫
    (Scheme.Modules.pullback g).mapIso ef ≪≫ eg
  let l := (Scheme.Modules.pullbackComp g f).symm.app A.L ≪≫
    (Scheme.Modules.pullback g).mapIso lf ≪≫ lg
  have he (U : Y.Opens) (z : A.E.val.obj (op U)) :
      (adjunct e.hom).val.app (op U) z =
        (adjunct eg.hom).val.app (op (f ⁻¹ᵁ U)) ((adjunct ef.hom).val.app (op U) z) :=
    adjunct_comp_apply (f := f) (g := g) ef.hom eg.hom U z
  have hl (U : Y.Opens) (z : A.L.val.obj (op U)) :
      (adjunct l.hom).val.app (op U) z =
        (adjunct lg.hom).val.app (op (f ⁻¹ᵁ U)) ((adjunct lf.hom).val.app (op U) z) :=
    adjunct_comp_apply (f := f) (g := g) lf.hom lg.hom U z
  refine ⟨e, l, tf ≫ (Scheme.Modules.pushforward f).map tg ≫
      (Scheme.Modules.pushforwardComp g f).hom.app (square C.L),
    free_zero_hom_ext _ _, ?_, ?_⟩
  · intro U a b
    change tg.val.app (op (f ⁻¹ᵁ U)) (tf.val.app (op U) (tensorSection U a b)) = _
    rw [htf]
    erw [htg (f ⁻¹ᵁ U) _ _, hl U a, hl U b]
    rfl
  · intro U s
    change tg.val.app (op (f ⁻¹ᵁ U))
      (tf.val.app (op U) (A.θ.hom.val.app (op U) (wedgeSection U s))) = _
    rw [hwf]
    erw [hwg (f ⁻¹ᵁ U) _]
    exact congrArg (fun z ↦ C.θ.hom.val.app (op ((g ≫ f) ⁻¹ᵁ U))
      (wedgeSection ((g ≫ f) ⁻¹ᵁ U) z)) (funext fun j ↦ (he U (s j)).symm)

-- The two identifications used to define the rank-zero families.
private noncomputable abbrev unit (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

private noncomputable abbrev sheafAdj (X : Scheme.{u}) :
    sheafify X ⊣ SheafOfModules.forget X.ringCatSheaf ⋙
      PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj) :=
  PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)

private noncomputable def toRestrictUnit (X : Scheme.{u}) :
    (unit X).val ≅
      (PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).obj (unit X).val :=
  PresheafOfModules.isoMk (fun U ↦
    (ModuleCat.restrictScalarsId'App _ rfl ((unit X).val.obj U)).symm)
    (fun _ _ _ ↦ rfl)

private noncomputable def liftUnitIso {P : X.PresheafOfModules} (e : P ≅ (unit X).val) :
    (sheafify X).obj P ≅ unit X := by
  let counitIso := @asIso (SheafOfModules.{u} X.ringCatSheaf) _ _ _
    ((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
      (𝟙 X.ringCatSheaf.obj)).counit.app (SheafOfModules.unit X.ringCatSheaf))
    (by infer_instance)
  exact (sheafify X).mapIso (e ≪≫ toRestrictUnit X) ≪≫ counitIso

private lemma liftUnitIso_apply {P : X.PresheafOfModules} (e : P ≅ (unit X).val)
    (U : X.Opens) (z : P.obj (op U)) :
    (liftUnitIso e).hom.val.app (op U) (sheafifySection P U z) = e.hom.app (op U) z := by
  have h : (sheafAdj X).homEquiv P (unit X) (liftUnitIso e).hom =
      (e ≪≫ toRestrictUnit X).hom := by
    unfold liftUnitIso
    simp only [Iso.trans_hom]
    apply ((sheafAdj X).homEquiv P (unit X)).symm.injective
    rw [Equiv.symm_apply_apply]
    exact (Adjunction.homEquiv_counit (sheafAdj X) P (unit X) _).symm
  rw [Adjunction.homEquiv_unit] at h
  exact ConcreteCategory.congr_hom (congrArg (fun a => a.app (op U)) h) z

private noncomputable def wedgeZeroRaw (E : X.Modules) :
    wedgePresheaf E.val 0 ≅ (unit X).val :=
  PresheafOfModules.isoMk (fun U ↦ ModuleCat.exteriorPower.iso₀ (R := Γ(X, U.unop)) (E.val.obj U))
    (fun U V i ↦ by
      apply ModuleCat.exteriorPower.hom_ext
      ext s
      symm
      change (X.presheaf.map i) ((ModuleCat.exteriorPower.iso₀ (R := Γ(X, U.unop)) (E.val.obj U)).hom
        (ModuleCat.exteriorPower.mk s)) =
        (ModuleCat.exteriorPower.iso₀ (R := Γ(X, V.unop)) (E.val.obj V)).hom
          (wedgeRestriction E.val 0 i (ModuleCat.exteriorPower.mk s))
      erw [ModuleCat.exteriorPower.iso₀_hom_apply (R := Γ(X, U.unop))]
      erw [show wedgeRestriction E.val 0 i (ModuleCat.exteriorPower.mk s) =
        ModuleCat.exteriorPower.mk (R := Γ(X, V.unop)) (E.val.restrictₛₗ i ∘ s) from
          ModuleCat.exteriorPower.desc_mk _ _]
      erw [ModuleCat.exteriorPower.iso₀_hom_apply (R := Γ(X, V.unop))]
      exact (X.presheaf.map i).hom.map_one)

private noncomputable def wedgeZeroIso (E : X.Modules) : determinant E 0 ≅ unit X :=
  liftUnitIso (wedgeZeroRaw E)

private lemma wedgeZeroIso_apply (E : X.Modules) (U : X.Opens)
    (s : Fin 0 → E.val.obj (op U)) :
    (wedgeZeroIso E).hom.val.app (op U) (wedgeSection U s) =
      (1 : Γ(X, U)) := by
  exact (liftUnitIso_apply (wedgeZeroRaw E) U _).trans
    (ModuleCat.exteriorPower.iso₀_hom_apply (R := Γ(X, U)) s)

private noncomputable def squareUnitRaw (X : Scheme.{u}) :
    squarePresheaf (unit X) ≅ (unit X).val :=
  @MonoidalCategoryStruct.leftUnitor _ _
    (PresheafOfModules.monoidalCategoryStruct (R := X.presheaf))
    (unit X).val

private noncomputable def squareUnitIso (X : Scheme.{u}) : square (unit X) ≅ unit X :=
  liftUnitIso (squareUnitRaw X)

private lemma squareUnitIso_apply (U : X.Opens) (a b : Γ(X, U)) :
    (squareUnitIso X).hom.val.app (op U) (tensorSection (L := unit X) U a b) = a * b := by
  exact (liftUnitIso_apply (squareUnitRaw X) U _).trans
    (ModuleCat.MonoidalCategory.leftUnitor_hom_apply
      (M := ModuleCat.of Γ(X, U) Γ(X, U)) a b)

private noncomputable def freeOneIso (X : Scheme.{u}) : free X 1 ≅ unit X := by
  letI : Unique (ULift.{u} (Fin 1)) := uniqueOfSubsingleton ⟨0⟩
  exact coproductUniqueIso (fun _ : ULift.{u} (Fin 1) ↦ unit X)

private lemma opens_final (f : X ⟶ Y) : (TopologicalSpace.Opens.map f.base).Final := by
  constructor
  intro U
  let T : StructuredArrow U (TopologicalSpace.Opens.map f.base) :=
    StructuredArrow.mk (Y := ⊤) (homOfLE le_top)
  apply isConnected_of_isTerminal _ (x := T)
  refine IsTerminal.ofUniqueHom (fun A ↦ ?_) ?_
  · exact StructuredArrow.homMk (homOfLE (show A.right ≤ (⊤ : Y.Opens) from le_top))
      (Subsingleton.elim _ _)
  · intro A a
    apply StructuredArrow.hom_ext
    exact Subsingleton.elim _ _

private lemma sheafPushforwardIsRightAdjoint (f : X ⟶ Y) :
    (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (inferInstance : (Scheme.Modules.pushforward f).IsRightAdjoint)

private lemma freeHasRank (X : Scheme.{u}) (n : ℕ) : HasRank (free X n) n := by
  intro x
  refine ⟨⊤, trivial, ⟨?_⟩⟩
  letI := opens_final (⊤ : X.Opens).ι
  letI := sheafPushforwardIsRightAdjoint (⊤ : X.Opens).ι
  exact (Scheme.Modules.restrictFunctorIsoPullback (⊤ : X.Opens).ι).app (free X n) ≪≫
    SheafOfModules.pullbackObjFreeIso (⊤ : X.Opens).ι.toRingCatSheafHom (ULift.{u} (Fin n))

private lemma unitHasRank (X : Scheme.{u}) : HasRank (unit X) 1 := by
  intro x
  refine ⟨⊤, trivial, ⟨?_⟩⟩
  exact Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι ≪≫ (freeOneIso _).symm

private noncomputable def model (X : Scheme.{u}) (i : unit X ≅ unit X) : Family X 0 0 where
  E := free X 0
  q := 𝟙 _
  quotient := inferInstance
  rank := freeHasRank X 0
  L := unit X
  line := unitHasRank X
  θ := wedgeZeroIso _ ≪≫ i ≪≫ (squareUnitIso X).symm

private abbrev res (U : X.Opens) : Γ(X, ⊤) ⟶ Γ(X, U) :=
  X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op

private noncomputable def unitMul (c : Γ(X, ⊤)) : unit X ⟶ unit X where
  val := {
    app := fun U ↦ ModuleCat.ofHom (LinearMap.lsmul Γ(X, U.unop) Γ(X, U.unop) (res U.unop c))
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      change res V.unop c * (X.presheaf.map i) (show Γ(X, U.unop) from a) =
        (X.presheaf.map i) (res U.unop c * (show Γ(X, U.unop) from a))
      rw [map_mul]
      congr 1
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl }

private lemma unitMul_apply (c : Γ(X, ⊤)) (U : X.Opens) (a : Γ(X, U)) :
    (unitMul c).val.app (op U) a = res U c * a := rfl

private lemma unitMul_comp_eq_one (a b : Γ(X, ⊤)) (h : a * b = 1) :
    unitMul a ≫ unitMul b = 𝟙 (unit X) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change res U.unop b * (res U.unop a * (show Γ(X, U.unop) from z)) =
    (show Γ(X, U.unop) from z)
  rw [← mul_assoc, mul_comm (res U.unop b), ← map_mul, h, map_one, one_mul]

private noncomputable def unitMulIso (c : Γ(X, ⊤)ˣ) : unit X ≅ unit X where
  hom := unitMul (c : Γ(X, ⊤))
  inv := unitMul (↑c⁻¹ : Γ(X, ⊤))
  hom_inv_id := unitMul_comp_eq_one _ _ (Units.mul_inv c)
  inv_hom_id := unitMul_comp_eq_one _ _ (Units.inv_mul c)

private lemma unit_end_apply (k : unit X ⟶ unit X) (U : X.Opens) (a : Γ(X, U)) :
    k.val.app (op U) a = res U (k.val.app (op ⊤) (1 : Γ(X, ⊤))) * a := by
  have h := PresheafOfModules.naturality_apply k.val
    (homOfLE le_top : U ⟶ ⊤).op (1 : Γ(X, ⊤))
  change k.val.app (op U) (res U 1) = res U (k.val.app (op ⊤) (1 : Γ(X, ⊤))) at h
  rw [map_one] at h
  have hl := (k.val.app (op U)).hom.map_smul a (1 : Γ(X, U))
  change (show Γ(X, U) from k.val.app (op U) (a * (1 : Γ(X, U)))) =
    a * (show Γ(X, U) from k.val.app (op U) (1 : Γ(X, U))) at hl
  rw [mul_one, h, mul_comm] at hl
  exact hl

private lemma square_hom_ext {L M : X.Modules} {a b : square L ⟶ M}
    (h : ∀ (U : X.Opens) (x y : L.val.obj (op U)),
      a.val.app (op U) (tensorSection U x y) =
        b.val.app (op U) (tensorSection U x y)) :
    a = b := by
  apply ((sheafAdj X).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  exact h U.unop x y

private lemma squareUnitIso_injective (U : X.Opens) :
    Function.Injective (fun x ↦ (squareUnitIso X).hom.val.app (op U) x) :=
  (ConcreteCategory.bijective_of_isIso
    (((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso (squareUnitIso X)).hom)).1

private lemma model_apply (c : Γ(X, ⊤)ˣ) (U : X.Opens)
    (s : Fin 0 → (free X 0).val.obj (op U)) :
    (squareUnitIso X).hom.val.app (op U)
      ((model X (unitMulIso c)).θ.hom.val.app (op U) (wedgeSection U s)) =
      res U (c : Γ(X, ⊤)) := by
  change ((model X (unitMulIso c)).θ.hom ≫ (squareUnitIso X).hom).val.app
    (op U) (wedgeSection U s) = _
  have h : (model X (unitMulIso c)).θ.hom ≫ (squareUnitIso X).hom =
      (wedgeZeroIso (free X 0)).hom ≫ unitMul (c : Γ(X, ⊤)) := by
    change ((wedgeZeroIso (free X 0)).hom ≫ (unitMulIso c).hom ≫
      (squareUnitIso X).inv) ≫ (squareUnitIso X).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [h]
  change (unitMul (c : Γ(X, ⊤))).val.app (op U)
    ((wedgeZeroIso (free X 0)).hom.val.app (op U) (wedgeSection U s)) = _
  rw [wedgeZeroIso_apply, unitMul_apply, mul_one]

private lemma res_appTop (f : X ⟶ Y) (U : Y.Opens) (c : Γ(Y, ⊤)) :
    res (f ⁻¹ᵁ U) (f.appTop c) = f.app U (res U c) := by
  exact (ConcreteCategory.congr_hom (f.naturality (homOfLE le_top : U ⟶ ⊤).op) c).symm

private noncomputable def unitPullbackIso {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
    [Functor.IsContinuous F J K]
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
    [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint] [F.Final] :
    (SheafOfModules.pullback φ).obj (SheafOfModules.unit S) ≅ SheafOfModules.unit R :=
  asIso (SheafOfModules.pullbackObjUnitToUnit φ)

set_option maxHeartbeats 1200000 in
private lemma model_basechange (f : X ⟶ Y)
    (c : Γ(Y, ⊤)ˣ) (d k : Γ(X, ⊤)ˣ)
    (h : (k : Γ(X, ⊤)) * (k : Γ(X, ⊤)) * f.appTop (c : Γ(Y, ⊤)) = d) :
    IsPullback f (model Y (unitMulIso c)) (model X (unitMulIso d)) := by
  have : (TopologicalSpace.Opens.map f.base).Final := opens_final f
  have : (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
    sheafPushforwardIsRightAdjoint f
  let l₀ : (Scheme.Modules.pullback f).obj (unit Y) ≅ unit X :=
    unitPullbackIso (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom
  let j : unit Y ⟶ (Scheme.Modules.pushforward f).obj (unit X) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have hl (U : Y.Opens) (a : Γ(Y, U)) :
      (adjunct (f := f) (M := unit Y) (N := unit X) (l₀ ≪≫ unitMulIso k).hom).val.app (op U) a =
        res (f ⁻¹ᵁ U) (k : Γ(X, ⊤)) * f.app U a := by
    simp only [Iso.trans_hom, adjunct, Adjunction.homEquiv_naturality_right]
    have h₀ :=
      SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        f.toRingCatSheafHom
    change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (unit Y) (unit X)
      l₀.hom = j at h₀
    rw [h₀]
    rfl
  let t : square (unit Y) ⟶ (Scheme.Modules.pushforward f).obj (square (unit X)) :=
    (squareUnitIso Y).hom ≫ j ≫
      (Scheme.Modules.pushforward f).map (unitMul ((k : Γ(X, ⊤)) * (k : Γ(X, ⊤))) ≫
        (squareUnitIso X).inv)
  have ht (U : Y.Opens) (z : (square (unit Y)).val.obj (op U)) :
      (squareUnitIso X).hom.val.app (op (f ⁻¹ᵁ U)) (t.val.app (op U) z) =
        res (f ⁻¹ᵁ U) ((k : Γ(X, ⊤)) * (k : Γ(X, ⊤))) *
          f.app U ((squareUnitIso Y).hom.val.app (op U) z) := by
    change (t ≫ (Scheme.Modules.pushforward f).map (squareUnitIso X).hom).val.app (op U) z = _
    have he : t ≫ (Scheme.Modules.pushforward f).map (squareUnitIso X).hom =
        (squareUnitIso Y).hom ≫ j ≫
          (Scheme.Modules.pushforward f).map (unitMul ((k : Γ(X, ⊤)) * (k : Γ(X, ⊤)))) := by
      dsimp only [t]
      simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Category.comp_id]
    rw [he]
    rfl
  refine ⟨SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (ULift.{u} (Fin 0)),
    l₀ ≪≫ unitMulIso k, t, free_zero_hom_ext _ _, ?_, ?_⟩
  · intro U a b
    apply squareUnitIso_injective (f ⁻¹ᵁ U)
    dsimp only
    erw [ht, squareUnitIso_apply, squareUnitIso_apply, hl, hl, map_mul, map_mul]
    exact mul_mul_mul_comm (res (f ⁻¹ᵁ U) (k : Γ(X, ⊤)))
      (res (f ⁻¹ᵁ U) (k : Γ(X, ⊤))) (f.app U a) (f.app U b)
  · intro U s
    apply squareUnitIso_injective (f ⁻¹ᵁ U)
    dsimp only
    erw [ht, model_apply, model_apply, ← res_appTop, ← map_mul, h]

private lemma res_top (a : Γ(X, ⊤)) : res (⊤ : X.Opens) a = a := by
  change X.presheaf.map ((homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op) a = a
  have h : ((homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op) = 𝟙 (op ⊤) :=
    Subsingleton.elim _ _
  exact ConcreteCategory.congr_hom ((congrArg X.presheaf.map h).trans
    (X.presheaf.map_id (op ⊤))) a

set_option maxHeartbeats 900000 in
private lemma incompatible_models (hne : (-1 : Γ(X, ⊤)) ≠ 1)
    (hfield : ∀ c : Γ(X, ⊤), c ≠ 0 → c * c = 1)
    {A : Family Y 0 0} (f : X ⟶ Y)
    (hp : IsPullback f A (model X (unitMulIso 1)))
    (hm : IsPullback f A (model X (unitMulIso (-1)))) : False := by
  obtain ⟨ep, lp, tp, _, htp, hwp⟩ := hp
  obtain ⟨em, lm, tm, _, htm, hwm⟩ := hm
  change (Scheme.Modules.pullback f).obj A.L ≅ unit X at lp lm
  -- The two line isomorphisms differ by multiplication by a single global scalar.
  let k : unit X ≅ unit X := lp.symm ≪≫ lm
  let c : Γ(X, ⊤) := k.hom.val.app (op ⊤) (1 : Γ(X, ⊤))
  have hc : c ≠ 0 := by
    intro hc
    have hi := ConcreteCategory.congr_hom
      (congrArg (fun (m : unit X ⟶ unit X) ↦ m.val.app (op ⊤)) k.hom_inv_id)
      (1 : Γ(X, ⊤))
    change k.inv.val.app (op ⊤) c = (1 : Γ(X, ⊤)) at hi
    rw [hc] at hi
    erw [map_zero] at hi
    change (0 : Γ(X, ⊤)) = 1 at hi
    exact hne ((congrArg (fun z : Γ(X, ⊤) ↦ -z) hi).symm.trans (neg_zero.trans hi))
  have hk (U : Y.Opens) (a : A.L.val.obj (op U)) :
      (adjunct lm.hom).val.app (op U) a =
        (show Γ(X, f ⁻¹ᵁ U) from res (f ⁻¹ᵁ U) c *
          (show Γ(X, f ⁻¹ᵁ U) from (adjunct lp.hom).val.app (op U) a)) := by
    have h : lm.hom = lp.hom ≫ k.hom := by
      change lm.hom = lp.hom ≫ lp.inv ≫ lm.hom
      rw [← Category.assoc, lp.hom_inv_id, Category.id_comp]
    simp only [adjunct, h, Adjunction.homEquiv_naturality_right]
    exact unit_end_apply k.hom (f ⁻¹ᵁ U) _
  have ht : tp = tm := by
    apply square_hom_ext
    intro U a b
    erw [htp U a b, htm U a b]
    apply squareUnitIso_injective (f ⁻¹ᵁ U)
    dsimp only
    erw [squareUnitIso_apply, squareUnitIso_apply, hk U a, hk U b]
    have hc' : res (f ⁻¹ᵁ U) c * res (f ⁻¹ᵁ U) c = 1 := by
      rw [← map_mul, hfield c hc, map_one]
    rw [mul_mul_mul_comm, hc', one_mul]
    rfl
  let s : Fin 0 → A.E.val.obj (op ⊤) := Fin.elim0
  have h := (hwm ⊤ s).symm.trans (ht ▸ hwp ⊤ s)
  have hh := congrArg (fun a ↦ (squareUnitIso X).hom.val.app (op ⊤) a) h
  erw [model_apply (-1 : Γ(X, ⊤)ˣ), model_apply (1 : Γ(X, ⊤)ˣ)] at hh
  change res (⊤ : X.Opens) (↑(-1 : Γ(X, ⊤)ˣ)) =
    res (⊤ : X.Opens) (↑(1 : Γ(X, ⊤)ˣ)) at hh
  apply hne
  simpa only [res_top, Units.val_neg, Units.val_one] using hh

private lemma zmod3_square (a : ZMod 3) (ha : a ≠ 0) : a * a = 1 := by
  have h : ∀ a : ZMod 3, a ≠ 0 → a * a = 1 := by decide
  exact h a ha

set_option maxHeartbeats 1000000 in
private lemma no_rank_zero_universal :
    ¬ (∃ (Y : Scheme.{u}) (A : Family Y 0 0),
      ∀ (X : Scheme.{u}) (B : Family X 0 0), ∃! f : X ⟶ Y, IsPullback f A B) := by
  rintro ⟨Y, A, hA⟩
  let R := ULift.{u} (ZMod 3)
  let K := AlgebraicClosure R
  let S : Scheme.{u} := Spec (.of R)
  let T : Scheme.{u} := Spec (.of K)
  let φ : CommRingCat.of R ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap R K)
  let g : T ⟶ S := Spec.map φ
  have hflat : Flat g := by
    apply Flat.SpecMap_iff.mpr
    change (algebraMap R K).Flat
    rw [RingHom.flat_algebraMap_iff]
    exact Module.Flat.of_free
  have hsurj : Surjective g := by
    constructor
    intro x
    exact ⟨default, Subsingleton.elim _ _⟩
  have : Epi g := Flat.epi_of_flat_of_surjective g
  let P : Family S 0 0 := model S (unitMulIso 1)
  let M : Family S 0 0 := model S (unitMulIso (-1))
  let Q : Family T 0 0 := model T (unitMulIso 1)
  obtain ⟨fp, hp, _⟩ := hA S P
  obtain ⟨fm, hm, _⟩ := hA S M
  obtain ⟨fq, _, hu⟩ := hA T Q
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by decide)
  have hρ₀ : ρ ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hρ
    exact neg_ne_zero.mpr one_ne_zero hρ.symm
  let k : Γ(T, ⊤)ˣ :=
    Units.map (Scheme.ΓSpecIso (.of K)).inv.hom (Units.mk0 ρ hρ₀)
  have hk : (k : Γ(T, ⊤)) * (k : Γ(T, ⊤)) = -1 := by
    change (Scheme.ΓSpecIso (.of K)).inv ρ * (Scheme.ΓSpecIso (.of K)).inv ρ = _
    rw [← map_mul, ← pow_two, hρ, map_neg, map_one]
  have hp' : IsPullback g P Q := model_basechange g 1 1 1 (by simp)
  have hm' : IsPullback g M Q := model_basechange g (-1) 1 k (by simp [hk])
  -- The classifying morphisms agree after the faithfully flat base change.
  have he : fp = fm :=
    (cancel_epi g).mp ((hu _ (isPullback_comp_zero hp hp')).trans
      (hu _ (isPullback_comp_zero hm hm')).symm)
  let e : Γ(S, ⊤) ≃+* ZMod 3 :=
    (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.trans ULift.ringEquiv
  have hne : (-1 : Γ(S, ⊤)) ≠ 1 := by
    intro h
    have hd : (-1 : ZMod 3) ≠ 1 := by decide
    exact hd (by simpa using congrArg e h)
  have hfield (c : Γ(S, ⊤)) (hc : c ≠ 0) : c * c = 1 := by
    have hc' : e c ≠ 0 := by
      intro hz
      apply hc
      apply e.injective
      simpa using hz
    apply e.injective
    simpa using zmod3_square (e c) hc'
  apply incompatible_models hne hfield fp hp
  rw [he]
  exact hm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362480.main) := by
  intro h
  exact no_rank_zero_universal (h 0 0)
