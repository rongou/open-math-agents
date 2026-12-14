import OMAStatements.S_mo_489220
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-
Crux: For every universe u, scheme X : Scheme.{u}, opens U V : X.Opens
with U ⊔ V = ⊤, and units g h : Γ((U ⊓ V).toScheme, ⊤)ˣ, there exists
an isomorphism from tensorModules (gluedStructure U V g)
(gluedStructure U V h) to gluedStructure U V (g * h). Here each glued
module has transition from V coordinates to U coordinates given by its unit.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry LaurentPolynomial

universe u

namespace OMA.S_mo_489220

private noncomputable def restrictScalar {X : Scheme.{u}} {U V : X.Opens}
    (e : U ≤ V) : Γ(X, V) ⟶ Γ(X, U) :=
  X.presheaf.map (homOfLE e).op

private noncomputable def mulStructure {X : Scheme.{u}} (a : Γ(X, ⊤)) :
    structureModule X ⟶ structureModule X :=
  let M := SheafOfModules.unit X.ringCatSheaf
  M.unitHomEquiv.symm <| PresheafOfModules.sectionsMk
    (fun U => restrictScalar (le_top : U.unop ≤ ⊤) a) (fun U V e => by
      change X.presheaf.map e (restrictScalar (le_top : U.unop ≤ ⊤) a) =
        restrictScalar (le_top : V.unop ≤ ⊤) a
      show (restrictScalar (le_top : U.unop ≤ ⊤) ≫ X.presheaf.map e) a = _
      unfold restrictScalar
      rw [← Functor.map_comp]
      rfl)

private theorem mulStructure_apply {X : Scheme.{u}} (a : Γ(X, ⊤))
    (U : X.Opens) (b : Γ(X, U)) :
    (mulStructure a).app U b = b * restrictScalar (le_top : U ≤ ⊤) a := rfl

private theorem mulStructure_pushforward_unit {X Y : Scheme.{u}} (f : X ⟶ Y)
    (a : Γ(Y, ⊤)) :
    mulStructure a ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward f).map (mulStructure (f.appTop a)) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext b
  change Γ(Y, U) at b
  change f.app U ((mulStructure a).app U b) =
    (mulStructure (f.appTop a)).app (f ⁻¹ᵁ U) (f.app U b)
  rw [mulStructure_apply, mulStructure_apply, map_mul]
  congr 1
  exact ConcreteCategory.congr_hom (f.naturality (homOfLE (le_top : U ≤ ⊤)).op) a

private noncomputable def mulStructureIso {X : Scheme.{u}} (a : Γ(X, ⊤)ˣ) :
    structureModule X ≅ structureModule X where
  hom := mulStructure a
  inv := mulStructure ↑a⁻¹
  hom_inv_id := by
    apply Scheme.Modules.hom_ext
    intro U
    ext b
    change Γ(X, U) at b
    change (mulStructure ↑a⁻¹).app U ((mulStructure ↑a).app U b) = b
    rw [mulStructure_apply, mulStructure_apply, mul_assoc, ← map_mul]
    simp <;> rfl
  inv_hom_id := by
    apply Scheme.Modules.hom_ext
    intro U
    ext b
    change Γ(X, U) at b
    change (mulStructure ↑a).app U ((mulStructure ↑a⁻¹).app U b) = b
    rw [mulStructure_apply, mulStructure_apply, mul_assoc, ← map_mul]
    simp <;> rfl

private theorem structure_hom_ext_top {X : Scheme.{u}} {M : X.Modules}
    (f g : structureModule X ⟶ M)
    (h : f.app ⊤ (1 : Γ(X, ⊤)) = g.app ⊤ (1 : Γ(X, ⊤))) : f = g := by
  let s := M.unitHomEquiv f
  let t := M.unitHomEquiv g
  apply M.unitHomEquiv.injective
  change s = t
  apply PresheafOfModules.sections_ext
  intro U
  let i : op (⊤ : X.Opens) ⟶ U := (homOfLE (le_top : U.unop ≤ ⊤)).op
  have h' : s.val (op ⊤) = t.val (op ⊤) := h
  exact (s.property i).symm.trans ((congrArg _ h').trans (t.property i))

private theorem structure_hom_is_mul {X : Scheme.{u}}
    (f : structureModule X ⟶ structureModule X) : f = mulStructure (f.app ⊤ (1 : Γ(X, ⊤))) := by
  apply structure_hom_ext_top
  let a : Γ(X, ⊤) := f.app ⊤ (1 : Γ(X, ⊤))
  change a = (mulStructure a).app ⊤ (1 : Γ(X, ⊤))
  exact (show a = 1 * restrictScalar (le_top : (⊤ : X.Opens) ≤ ⊤) a by
    change a = 1 * X.presheaf.map (𝟙 (op ⊤)) a
    simp).trans (mulStructure_apply a ⊤ 1).symm

private noncomputable def structureIsoScalar {X : Scheme.{u}}
    (e : structureModule X ≅ structureModule X) : Γ(X, ⊤)ˣ := by
  let a : Γ(X, ⊤) := e.hom.app ⊤ (1 : Γ(X, ⊤))
  let b : Γ(X, ⊤) := e.inv.app ⊤ (1 : Γ(X, ⊤))
  have h : e.inv.app ⊤ a = (1 : Γ(X, ⊤)) :=
    ConcreteCategory.congr_hom (congrArg (fun f => Scheme.Modules.Hom.app f ⊤) e.hom_inv_id)
      (1 : Γ(X, ⊤))
  have h' : (mulStructure b).app ⊤ a = (1 : Γ(X, ⊤)) :=
    (congrArg (fun (f : structureModule X ⟶ structureModule X) => (f.app ⊤ a : Γ(X, ⊤)))
      (structure_hom_is_mul e.inv)).symm.trans h
  have hb : restrictScalar (le_top : (⊤ : X.Opens) ≤ ⊤) b = b := by
    change (X.presheaf.map (𝟙 (op (⊤ : X.Opens)))) b = b
    exact ConcreteCategory.congr_hom (X.presheaf.map_id (op (⊤ : X.Opens))) b
  exact Units.mkOfMulEqOne a b (((congrArg (a * ·) hb).symm.trans
    (mulStructure_apply b ⊤ a).symm).trans h')

private noncomputable def openStructure {X : Scheme.{u}} (U : X.Opens) : X.Modules :=
  (Scheme.Modules.pushforward U.ι).obj (structureModule U.toScheme)

private noncomputable def openStructureMap {X : Scheme.{u}} {U V : X.Opens} (e : U ≤ V) :
    openStructure V ⟶ openStructure U :=
  let f := X.homOfLE e
  (Scheme.Modules.pushforward V.ι).map
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
    ((Scheme.Modules.pushforwardComp f V.ι).app (structureModule U.toScheme)).hom ≫
    ((Scheme.Modules.pushforwardCongr (X.homOfLE_ι e)).app (structureModule U.toScheme)).hom

private theorem openStructureMap_app {X : Scheme.{u}} {U V : X.Opens} (e : U ≤ V)
    (A : X.Opens) (b : Γ(V.toScheme, V.ι ⁻¹ᵁ A)) :
    (openStructureMap e).app A b =
      restrictScalar (show U.ι ''ᵁ (U.ι ⁻¹ᵁ A) ≤ V.ι ''ᵁ (V.ι ⁻¹ᵁ A) by
        simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
        exact inf_le_inf_right _ e) b := by
  let q := X.homOfLE e
  have he : U.ι ⁻¹ᵁ A = q ⁻¹ᵁ (V.ι ⁻¹ᵁ A) := by
    rw [← Scheme.Hom.comp_preimage, X.homOfLE_ι e]
  change (q.appLE (V.ι ⁻¹ᵁ A) (U.ι ⁻¹ᵁ A) he.le) b = _
  rw [Scheme.homOfLE_appLE]
  rfl

private noncomputable def openStructureBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    openStructure U ⟶ (Scheme.Modules.pushforward f).obj (openStructure (f ⁻¹ᵁ U)) :=
  let q := f ∣_ U
  let V := f ⁻¹ᵁ U
  (Scheme.Modules.pushforward U.ι).map
      (SheafOfModules.unitToPushforwardObjUnit q.toRingCatSheafHom) ≫
    ((Scheme.Modules.pushforwardComp q U.ι).app (structureModule V.toScheme)).hom ≫
    ((Scheme.Modules.pushforwardCongr (morphismRestrict_ι f U)).app (structureModule V.toScheme)).hom ≫
    ((Scheme.Modules.pushforwardComp V.ι f).app (structureModule V.toScheme)).inv

private theorem openStructureBaseChange_app {X Y : Scheme.{u}} (f : X ⟶ Y) (U A : Y.Opens)
    (b : Γ(U.toScheme, U.ι ⁻¹ᵁ A)) :
    (openStructureBaseChange f U).app A b =
      f.appLE (U.ι ''ᵁ (U.ι ⁻¹ᵁ A)) ((f ⁻¹ᵁ U).ι ''ᵁ ((f ⁻¹ᵁ U).ι ⁻¹ᵁ (f ⁻¹ᵁ A)))
        (by
          simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
          exact le_of_eq rfl) b := by
  let V := f ⁻¹ᵁ U
  have he : V.ι ⁻¹ᵁ (f ⁻¹ᵁ A) = (f ∣_ U) ⁻¹ᵁ (U.ι ⁻¹ᵁ A) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, morphismRestrict_ι f U]
  change ((f ∣_ U).appLE (U.ι ⁻¹ᵁ A) (V.ι ⁻¹ᵁ (f ⁻¹ᵁ A)) he.le) b = _
  rw [morphismRestrict_appLE]
  rfl

private theorem openStructureBaseChange_natural {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U V : Y.Opens} (e : U ≤ V) :
    openStructureMap e ≫ openStructureBaseChange f U =
      openStructureBaseChange f V ≫
        (Scheme.Modules.pushforward f).map
          (openStructureMap (show f ⁻¹ᵁ U ≤ f ⁻¹ᵁ V from fun _ hz => e hz)) := by
  apply Scheme.Modules.hom_ext
  intro A
  ext b
  change Γ(V.toScheme, V.ι ⁻¹ᵁ A) at b
  let e' : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ V := fun _ hz => e hz
  change (openStructureBaseChange f U).app A ((openStructureMap e).app A b) =
    (openStructureMap e').app (f ⁻¹ᵁ A) ((openStructureBaseChange f V).app A b)
  let z := (openStructureMap e).app A b
  let z' := (openStructureBaseChange f V).app A b
  have h₁ := openStructureBaseChange_app f U A z
  have h₂ := openStructureMap_app e A b
  have h₃ := openStructureMap_app e' (f ⁻¹ᵁ A) z'
  have h₄ := openStructureBaseChange_app f V A b
  change (openStructureBaseChange f U).app A z =
    (openStructureMap e').app (f ⁻¹ᵁ A) z'
  rw [h₁, h₃]
  dsimp only [z, z']
  rw [h₂, h₄]
  let S := U.ι ''ᵁ (U.ι ⁻¹ᵁ A)
  let T := V.ι ''ᵁ (V.ι ⁻¹ᵁ A)
  let S' := (f ⁻¹ᵁ U).ι ''ᵁ ((f ⁻¹ᵁ U).ι ⁻¹ᵁ (f ⁻¹ᵁ A))
  let T' := (f ⁻¹ᵁ V).ι ''ᵁ ((f ⁻¹ᵁ V).ι ⁻¹ᵁ (f ⁻¹ᵁ A))
  have hST : S ≤ T := by
    simp only [S, T, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_le_inf_right _ e
  have hST' : S' ≤ T' := by
    simp only [S', T', Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_le_inf_right _ e'
  have hS : S' ≤ f ⁻¹ᵁ S := by
    simp only [S, S', Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact le_rfl
  have hT : T' ≤ f ⁻¹ᵁ T := by
    simp only [T, T', Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact le_rfl
  change (restrictScalar hST ≫ f.appLE S S' hS) b =
    (f.appLE T T' hT ≫ restrictScalar hST') b
  exact ConcreteCategory.congr_hom
    ((f.map_appLE hS (homOfLE hST).op).trans
      (f.appLE_map hT (homOfLE hST').op).symm) b

private theorem openStructureBaseChange_mul {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (a : Γ(U.toScheme, ⊤)) :
    (Scheme.Modules.pushforward U.ι).map (mulStructure a) ≫ openStructureBaseChange f U =
      openStructureBaseChange f U ≫ (Scheme.Modules.pushforward f).map
        ((Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι).map (mulStructure ((f ∣_ U).appTop a))) := by
  apply Scheme.Modules.hom_ext
  intro A
  ext b
  change Γ(U.toScheme, U.ι ⁻¹ᵁ A) at b
  let q := f ∣_ U
  let B := U.ι ⁻¹ᵁ A
  let C := (f ⁻¹ᵁ U).ι ⁻¹ᵁ (f ⁻¹ᵁ A)
  have he : C = q ⁻¹ᵁ B := by
    dsimp only [B, C, q]
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, morphismRestrict_ι f U]
  change q.appLE B C he.le (b * restrictScalar (le_top : B ≤ ⊤) a) =
    q.appLE B C he.le b * restrictScalar (le_top : C ≤ ⊤) (q.appTop a)
  rw [map_mul]
  apply congrArg (q.appLE B C he.le b * ·)
  have h₁ : restrictScalar (le_top : B ≤ ⊤) ≫ q.appLE B C he.le = q.appLE ⊤ C le_top :=
    q.map_appLE he.le (homOfLE (le_top : B ≤ ⊤)).op
  have h₂ : q.appTop ≫ restrictScalar (le_top : C ≤ ⊤) = q.appLE ⊤ C le_top := rfl
  exact ConcreteCategory.congr_hom (h₁.trans h₂.symm) a

private theorem openStructureMap_app_isIso {X : Scheme.{u}} {U V W : X.Opens}
    (e : U ≤ V) (h : V ⊓ W ≤ U) : IsIso ((openStructureMap e).app W) := by
  let Z := V.ι ⁻¹ᵁ W
  have hZW : V.ι ''ᵁ Z ≤ U := by
    simpa only [Z, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι] using h
  have heq : U.ι ''ᵁ (X.homOfLE e) ⁻¹ᵁ Z = V.ι ''ᵁ Z := by
    rw [Scheme.ι_image_homOfLE_eq_ι_image_inf, inf_eq_left.mpr hZW]
  haveI : IsIso ((X.homOfLE e).app Z) := by
    rw [Scheme.homOfLE_app]
    change IsIso (X.presheaf.map (eqToHom heq).op)
    infer_instance
  let F := forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
  have hpre : (X.homOfLE e) ⁻¹ᵁ Z = U.ι ⁻¹ᵁ W := by
    rw [show Z = V.ι ⁻¹ᵁ W from rfl, ← Scheme.Hom.comp_preimage, X.homOfLE_ι e]
  unfold openStructureMap
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    Category.id_comp]
  change IsIso (F.map ((X.homOfLE e).app Z) ≫
    (structureModule U.toScheme).presheaf.map (eqToHom hpre.symm).op)
  exact IsIso.comp_isIso' (Functor.map_isIso F _) (Functor.map_isIso _ _)

private noncomputable def gluedStructure {X : Scheme.{u}} (U V : X.Opens)
    (g : Γ((U ⊓ V).toScheme, ⊤)ˣ) : X.Modules :=
  pullback (openStructureMap (inf_le_left : U ⊓ V ≤ U))
    (openStructureMap (inf_le_right : U ⊓ V ≤ V) ≫
      (Scheme.Modules.pushforward (U ⊓ V).ι).map (mulStructureIso g).hom)

private noncomputable def gluedStructureBaseChangeUnit {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U V : Y.Opens} (g : Γ((U ⊓ V).toScheme, ⊤)ˣ) :
    Γ(((f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V)).toScheme, ⊤)ˣ :=
  Units.map (f ∣_ (U ⊓ V)).appTop.hom.toMonoidHom g

private noncomputable def gluedStructureBaseChangeHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U V : Y.Opens) (g : Γ((U ⊓ V).toScheme, ⊤)ˣ) :
    (Scheme.Modules.pullback f).obj (gluedStructure U V g) ⟶
      gluedStructure (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) (gluedStructureBaseChangeUnit f g) := by
  let W := U ⊓ V
  let W' := f ⁻¹ᵁ W
  let G := Scheme.Modules.pushforward f
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let l := openStructureMap (inf_le_left : W ≤ U)
  let r := openStructureMap (inf_le_right : W ≤ V) ≫
    (Scheme.Modules.pushforward W.ι).map (mulStructure (g : Γ(W.toScheme, ⊤)))
  let l' := openStructureMap (show W' ≤ f ⁻¹ᵁ U from fun _ hz => hz.1)
  let r' := openStructureMap (show W' ≤ f ⁻¹ᵁ V from fun _ hz => hz.2) ≫
    (Scheme.Modules.pushforward W'.ι).map (mulStructure ((f ∣_ W).appTop g))
  have hl : l ≫ openStructureBaseChange f W = openStructureBaseChange f U ≫ G.map l' :=
    openStructureBaseChange_natural f inf_le_left
  have hr : r ≫ openStructureBaseChange f W = openStructureBaseChange f V ≫ G.map r' := by
    let v := openStructureMap (inf_le_right : W ≤ V)
    let v' := openStructureMap (show W' ≤ f ⁻¹ᵁ V from fun _ hz => hz.2)
    let m := (Scheme.Modules.pushforward W.ι).map (mulStructure (g : Γ(W.toScheme, ⊤)))
    let m' := (Scheme.Modules.pushforward W'.ι).map (mulStructure ((f ∣_ W).appTop g))
    change (v ≫ m) ≫ openStructureBaseChange f W = openStructureBaseChange f V ≫ G.map (v' ≫ m')
    have hv : v ≫ openStructureBaseChange f W = openStructureBaseChange f V ≫ G.map v' :=
      openStructureBaseChange_natural f inf_le_right
    have hm : m ≫ openStructureBaseChange f W = openStructureBaseChange f W ≫ G.map m' :=
      openStructureBaseChange_mul f W g
    exact (Category.assoc v m (openStructureBaseChange f W)).trans
      ((congrArg (v ≫ ·) hm).trans ((Category.assoc v (openStructureBaseChange f W)
        (G.map m')).symm.trans ((congrArg (· ≫ G.map m') hv).trans
          ((Category.assoc (openStructureBaseChange f V) (G.map v') (G.map m')).trans
            (congrArg (openStructureBaseChange f V ≫ ·) (G.map_comp v' m').symm)))))
  let L := gluedStructure U V g
  change (Scheme.Modules.pullback f).obj L ⟶ pullback l' r'
  let a : L ⟶ G.obj (openStructure (f ⁻¹ᵁ U)) := pullback.fst l r ≫ openStructureBaseChange f U
  let b : L ⟶ G.obj (openStructure (f ⁻¹ᵁ V)) := pullback.snd l r ≫ openStructureBaseChange f V
  refine pullback.lift ((adj.homEquiv _ _).symm a) ((adj.homEquiv _ _).symm b) ?_
  apply (adj.homEquiv _ _).injective
  have hla := adj.homEquiv_naturality_right ((adj.homEquiv _ _).symm a) l'
  have hrb := adj.homEquiv_naturality_right ((adj.homEquiv _ _).symm b) r'
  have hh : a ≫ G.map l' = b ≫ G.map r' := by
    exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst l r ≫ ·) hl.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ openStructureBaseChange f W)
        (pullback.condition (f := l) (g := r))).trans ((Category.assoc _ _ _).trans
          ((congrArg (pullback.snd l r ≫ ·) hr).trans (Category.assoc _ _ _).symm)))))
  exact hla.trans ((congrArg (· ≫ G.map l') ((adj.homEquiv _ _).apply_symm_apply a)).trans
    (hh.trans ((congrArg (· ≫ G.map r') ((adj.homEquiv _ _).apply_symm_apply b)).symm.trans hrb.symm)))

private theorem gluedStructureLeft_app_isIso {X : Scheme.{u}} (U V : X.Opens)
    (g : Γ((U ⊓ V).toScheme, ⊤)ˣ)
    (A : X.Opens) (hA : A ≤ U) :
    IsIso ((pullback.fst (openStructureMap (inf_le_left : U ⊓ V ≤ U))
      (openStructureMap (inf_le_right : U ⊓ V ≤ V) ≫
        (Scheme.Modules.pushforward (U ⊓ V).ι).map (mulStructureIso g).hom)).app A) := by
  let f := openStructureMap (inf_le_left : U ⊓ V ≤ U)
  let m := (Scheme.Modules.pushforward (U ⊓ V).ι).map (mulStructureIso g).hom
  let h := openStructureMap (inf_le_right : U ⊓ V ≤ V) ≫ m
  let F : X.Modules ⥤ AddCommGrpCat.{u} :=
    SheafOfModules.evaluation X.ringCatSheaf (op A) ⋙ forget₂ _ _
  haveI : PreservesLimit (cospan f h) F := by
    change PreservesLimit (cospan f h :
      WalkingCospan ⥤ SheafOfModules X.ringCatSheaf)
      (SheafOfModules.evaluation X.ringCatSheaf (op A) ⋙ forget₂ _ _)
    infer_instance
  haveI hr : IsIso ((openStructureMap (inf_le_right : U ⊓ V ≤ V)).app A) :=
    openStructureMap_app_isIso _ (le_inf (inf_le_right.trans hA) inf_le_left)
  haveI : IsIso m := by
    dsimp only [m]
    infer_instance
  haveI : IsIso (m.app A) := inferInstance
  haveI hh : IsIso (F.map h) := by
    change IsIso ((openStructureMap (inf_le_right : U ⊓ V ≤ V)).app A ≫ m.app A)
    exact IsIso.comp_isIso' hr (inferInstance : IsIso (m.app A))
  exact (F.map_isPullback (IsPullback.of_hasPullback f h)).isIso_fst_of_isIso hh

private theorem gluedStructureLeft_restrict_isIso {X : Scheme.{u}} (U V : X.Opens)
    (g : Γ((U ⊓ V).toScheme, ⊤)ˣ) :
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map
      (pullback.fst (openStructureMap (inf_le_left : U ⊓ V ≤ U))
        (openStructureMap (inf_le_right : U ⊓ V ≤ V) ≫
          (Scheme.Modules.pushforward (U ⊓ V).ι).map (mulStructureIso g).hom))) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro A
  exact gluedStructureLeft_app_isIso U V g _ (U.ι_image_le A)

private noncomputable def gluedStructureLeft {X : Scheme.{u}} (U V : X.Opens)
    (g : Γ((U ⊓ V).toScheme, ⊤)ˣ) :
    (gluedStructure U V g).restrict U.ι ≅ structureModule U.toScheme := by
  let f := openStructureMap (inf_le_left : U ⊓ V ≤ U)
  let m := (Scheme.Modules.pushforward (U ⊓ V).ι).map (mulStructureIso g).hom
  let h := openStructureMap (inf_le_right : U ⊓ V ≤ V) ≫ m
  let p := (Scheme.Modules.restrictFunctor U.ι).map (pullback.fst f h)
  have hp : IsIso p := gluedStructureLeft_restrict_isIso U V g
  exact @asIso _ _ _ _ p hp ≪≫ (Scheme.Modules.restrictFunctorAdjCounitIso U.ι).app
    (structureModule U.toScheme)

private theorem gluedStructureRight_app_isIso {X : Scheme.{u}} (U V : X.Opens)
    (g : Γ((U ⊓ V).toScheme, ⊤)ˣ)
    (A : X.Opens) (hA : A ≤ V) :
    IsIso ((pullback.snd (openStructureMap (inf_le_left : U ⊓ V ≤ U))
      (openStructureMap (inf_le_right : U ⊓ V ≤ V) ≫
        (Scheme.Modules.pushforward (U ⊓ V).ι).map (mulStructureIso g).hom)).app A) := by
  let f := openStructureMap (inf_le_left : U ⊓ V ≤ U)
  let h := openStructureMap (inf_le_right : U ⊓ V ≤ V) ≫
    (Scheme.Modules.pushforward (U ⊓ V).ι).map (mulStructureIso g).hom
  let F : X.Modules ⥤ AddCommGrpCat.{u} :=
    SheafOfModules.evaluation X.ringCatSheaf (op A) ⋙ forget₂ _ _
  haveI : PreservesLimit (cospan f h) F := by
    change PreservesLimit (cospan f h :
      WalkingCospan ⥤ SheafOfModules X.ringCatSheaf)
      (SheafOfModules.evaluation X.ringCatSheaf (op A) ⋙ forget₂ _ _)
    infer_instance
  haveI hf : IsIso (F.map f) := by
    exact openStructureMap_app_isIso _ (le_inf inf_le_left (inf_le_right.trans hA))
  exact (F.map_isPullback (IsPullback.of_hasPullback f h)).isIso_snd_of_isIso hf

private theorem gluedStructureRight_restrict_isIso {X : Scheme.{u}} (U V : X.Opens)
    (g : Γ((U ⊓ V).toScheme, ⊤)ˣ) :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map
      (pullback.snd (openStructureMap (inf_le_left : U ⊓ V ≤ U))
        (openStructureMap (inf_le_right : U ⊓ V ≤ V) ≫
          (Scheme.Modules.pushforward (U ⊓ V).ι).map (mulStructureIso g).hom))) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro A
  exact gluedStructureRight_app_isIso U V g _ (V.ι_image_le A)

private noncomputable def gluedStructureRight {X : Scheme.{u}} (U V : X.Opens)
    (g : Γ((U ⊓ V).toScheme, ⊤)ˣ) :
    (gluedStructure U V g).restrict V.ι ≅ structureModule V.toScheme := by
  let f := openStructureMap (inf_le_left : U ⊓ V ≤ U)
  let h := openStructureMap (inf_le_right : U ⊓ V ≤ V) ≫
    (Scheme.Modules.pushforward (U ⊓ V).ι).map (mulStructureIso g).hom
  let p := (Scheme.Modules.restrictFunctor V.ι).map (pullback.snd f h)
  have hp : IsIso p := gluedStructureRight_restrict_isIso U V g
  exact @asIso _ _ _ _ p hp ≪≫ (Scheme.Modules.restrictFunctorAdjCounitIso V.ι).app
    (structureModule V.toScheme)

private theorem gluedStructure_isLineBundle {X : Scheme.{u}} {U V : X.Opens}
    (hUV : U ⊔ V = ⊤) (g : Γ((U ⊓ V).toScheme, ⊤)ˣ) :
    IsLineBundle (gluedStructure U V g) := by
  intro x
  have hx : x ∈ U ⊔ V := hUV.symm ▸ Opens.mem_top x
  rcases hx with hx | hx
  · exact ⟨U, hx, ⟨gluedStructureLeft U V g⟩⟩
  · exact ⟨V, hx, ⟨gluedStructureRight U V g⟩⟩

private theorem isIso_of_openCover {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {ι : Type*} (U : ι → X.Opens) (hU : ∀ x : X, ∃ i, x ∈ U i)
    (hφ : ∀ i, IsIso ((Scheme.Modules.restrictFunctor (U i).ι).map φ)) : IsIso φ := by
  let F := Scheme.Modules.toPresheaf X
  let M' : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨M.presheaf, M.isSheaf⟩
  let N' : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨N.presheaf, N.isSheaf⟩
  let φ' : M' ⟶ N' := ⟨F.map φ⟩
  have hφ' : IsIso φ' := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso φ').mpr
    intro x
    obtain ⟨i, hi⟩ := hU x
    let y : U i := ⟨x, hi⟩
    let e := Scheme.Modules.restrictStalkNatIso (U i).ι y
    haveI := hφ i
    have h := e.hom.naturality φ
    have hmap : IsIso ((Scheme.Modules.restrictFunctor (U i).ι ⋙
        Scheme.Modules.toPresheaf (U i).toScheme ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map φ) :=
      Functor.map_isIso (Scheme.Modules.toPresheaf (U i).toScheme ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y) _
    change IsIso ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ((U i).ι y)).map φ)
    haveI : IsIso (e.hom.app M ≫ (Scheme.Modules.toPresheaf X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} ((U i).ι y)).map φ) := by
      rw [← h]
      exact IsIso.comp_isIso' hmap (inferInstance : IsIso (e.hom.app N))
    exact IsIso.of_isIso_comp_left (e.hom.app M) _
  letI := hφ'
  haveI : IsIso (F.map φ) := (TopCat.Sheaf.forget AddCommGrpCat.{u} X).map_isIso φ'
  exact isIso_of_reflects_iso φ F

private theorem proper_projectiveSpaceToField (k : Type u) [Field k] (m : ℕ) :
    IsProper (projectiveSpaceToField k m) := by
  let grading := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) k
  letI : GradedAlgebra grading := MvPolynomial.gradedAlgebra
  let constants : k →+* grading 0 :=
    { toFun := fun a => ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b) }
  have hsurj : Function.Surjective constants := by
    intro a
    have ha : (a : MvPolynomial (Fin (m + 1)) k).totalDegree = 0 :=
      (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr a.property
    exact ⟨_, Subtype.ext (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha).symm⟩
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom constants)) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have hfinite : (algebraMap k (MvPolynomial (Fin (m + 1)) k)).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  haveI : Algebra.FiniteType (grading 0) (MvPolynomial (Fin (m + 1)) k) := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := constants)
    exact hfinite
  change IsProper (Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom constants))
  infer_instance

private theorem proper_over_field {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ FieldSpec k} (hp : IsProjectiveOverField p) : IsProper p := by
  obtain ⟨m, j, hj, rfl⟩ := hp
  letI := hj
  haveI := proper_projectiveSpaceToField k m
  infer_instance

private theorem proper_closed_subset_of_curve {T : Type*} [TopologicalSpace T]
    [T0Space T] [NoetherianSpace T] [IrreducibleSpace T]
    (hd : topologicalKrullDim T ≤ 1) {Z : Set T} (hZ : IsClosed Z)
    (hne : Z ≠ Set.univ) : Z.Finite ∧ ∀ z ∈ Z, IsClosed ({z} : Set T) := by
  classical
  obtain ⟨S, hS, hclosed, hirr, hEq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have hsingle : ∀ W ∈ S, ∃ w : T, W = {w} := by
    intro W hW
    let Q : IrreducibleCloseds T := ⟨W, hirr W hW, hclosed W hW⟩
    have hWZ : W ⊆ Z := hEq ▸ Set.subset_sUnion_of_mem hW
    let Ptop : IrreducibleCloseds T :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
    have hQ : Q < Ptop := lt_of_le_of_ne (Set.subset_univ _) (fun h => by
      have he : W = Set.univ := congrArg (fun P : IrreducibleCloseds T => (P : Set T)) h
      exact hne (Set.eq_univ_of_univ_subset (he ▸ hWZ)))
    have hmin : IsMin Q := ((Order.krullDim_le_one_iff.mp hd) Q).resolve_right
      (fun h => (not_le_of_gt hQ) (h hQ.le))
    obtain ⟨w, hw⟩ := (hirr W hW).nonempty
    let P : IrreducibleCloseds T :=
      ⟨closure ({w} : Set T), isIrreducible_singleton.closure, isClosed_closure⟩
    have hPQ : P ≤ Q := closure_minimal (Set.singleton_subset_iff.mpr hw) (hclosed W hW)
    have he : closure ({w} : Set T) = W :=
      congrArg (fun P : IrreducibleCloseds T => (P : Set T)) (le_antisymm hPQ (hmin hPQ))
    refine ⟨w, Set.Subset.antisymm (fun q hq => ?_) (Set.singleton_subset_iff.mpr hw)⟩
    let P' : IrreducibleCloseds T :=
      ⟨closure ({q} : Set T), isIrreducible_singleton.closure, isClosed_closure⟩
    have hP'Q : P' ≤ Q := closure_minimal (Set.singleton_subset_iff.mpr hq) (hclosed W hW)
    have he' : closure ({q} : Set T) = W :=
      congrArg (fun P : IrreducibleCloseds T => (P : Set T)) (le_antisymm hP'Q (hmin hP'Q))
    have hgq : IsGenericPoint q W := he'
    have hgw : IsGenericPoint w W := he
    exact Set.mem_singleton_iff.mpr (hgq.eq hgw)
  constructor
  · rw [hEq]
    exact hS.sUnion fun W hW => by
      obtain ⟨w, rfl⟩ := hsingle W hW
      exact Set.finite_singleton w
  · intro z hz
    rw [hEq] at hz
    obtain ⟨W, hW, hzW⟩ := Set.mem_sUnion.mp hz
    obtain ⟨w, rfl⟩ := hsingle W hW
    exact (Set.mem_singleton_iff.mp hzW).symm ▸ hclosed _ hW

private theorem proper_closed_subset_in_ambient {T : Type*} [TopologicalSpace T]
    [T0Space T] [NoetherianSpace T] {D Z : Set T}
    (hD : IsClosed D) (hi : IsIrreducible D) (hd : topologicalKrullDim D ≤ 1)
    (hZ : IsClosed Z) (hsub : Z ⊆ D) (hne : Z ≠ D) :
    Z.Finite ∧ ∀ z ∈ Z, IsClosed ({z} : Set T) := by
  letI : IrreducibleSpace D := isIrreducible_iff_irreducibleSpace.mp hi
  let Z' : Set D := Subtype.val ⁻¹' Z
  have hImage : Subtype.val '' Z' = Z :=
    Set.image_preimage_eq_of_subset (by simpa using hsub)
  have hne' : Z' ≠ Set.univ := fun h => hne <| by
    rw [← hImage, h, Set.image_univ, Subtype.range_val]
  obtain ⟨hf, hc⟩ := proper_closed_subset_of_curve hd
    (hZ.preimage continuous_subtype_val) hne'
  refine ⟨hImage ▸ hf.image Subtype.val, fun z hz => ?_⟩
  let z' : D := ⟨z, hsub hz⟩
  have hclosed := hD.isClosedEmbedding_subtypeVal.isClosedMap _ (hc z' hz)
  simpa only [Set.image_singleton] using hclosed

private theorem curve_not_subset {T : Type*} [TopologicalSpace T] [T0Space T]
    [NoetherianSpace T] {C D : Set T} (hC : IsClosed C) (hD : IsClosed D)
    (hi : IsIrreducible D) (hc1 : topologicalKrullDim C = 1)
    (hd1 : topologicalKrullDim D = 1) (hne : C ≠ D) : ¬ C ⊆ D := by
  intro hsub
  obtain ⟨hfin, hclosed⟩ := proper_closed_subset_in_ambient hD hi (hd1.le) hC hsub hne
  letI : Finite C := hfin.to_subtype
  letI : T1Space C := ⟨fun z => by
    have heq : (Subtype.val : C → T) ⁻¹' {z.val} = {z} := by
      ext w
      simp [Subtype.ext_iff]
    rw [← heq]
    exact (hclosed z.val z.property).preimage continuous_subtype_val⟩
  haveI : DiscreteTopology C := inferInstance
  have hd := topologicalKrullDim_zero_of_discreteTopology C
  rw [hc1] at hd
  norm_num at hd

private def otherCurves {T : Type*} [TopologicalSpace T] {ι : Type*}
    (C : ι → Closeds T) (i : ι) : Set T :=
  ⋃ j : {j : ι // j ≠ i}, (C j : Set T)

private theorem curve_intersection {T : Type*} [TopologicalSpace T] [T0Space T]
    [NoetherianSpace T] {ι : Type*} [Finite ι] {C : ι → Closeds T}
    (hC : Function.Injective C) (hir : ∀ i, IsIrreducible (C i : Set T))
    (hd : ∀ i, topologicalKrullDim (C i : Set T) = 1) (i : ι) :
    ((C i : Set T) ∩ otherCurves C i).Finite ∧
      ∀ z ∈ (C i : Set T) ∩ otherCurves C i, IsClosed ({z} : Set T) := by
  have hPair (j : {j : ι // j ≠ i}) :
      ((C i : Set T) ∩ C j).Finite ∧
        ∀ z ∈ (C i : Set T) ∩ C j, IsClosed ({z} : Set T) := by
    apply proper_closed_subset_in_ambient (C i).isClosed (hir i) (hd i).le
        ((C i).isClosed.inter (C j).isClosed) Set.inter_subset_left
    intro heq
    have hne : (C i : Set T) ≠ (C j : Set T) :=
      fun h => j.property (hC (SetLike.coe_injective h)).symm
    exact curve_not_subset (C i).isClosed (C j).isClosed (hir j) (hd i) (hd j) hne
      (heq ▸ Set.inter_subset_right)
  change (((C i : Set T) ∩ ⋃ j : {j : ι // j ≠ i}, (C j : Set T))).Finite ∧ _
  rw [Set.inter_iUnion]
  refine ⟨Set.finite_iUnion fun j => (hPair j).1, ?_⟩
  intro z hz
  unfold otherCurves at hz
  rw [Set.inter_iUnion] at hz
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
  exact (hPair j).2 z hj

private theorem closed_of_finite_closed_points {T : Type*} [TopologicalSpace T]
    {Z : Set T} (hf : Z.Finite) (hc : ∀ z ∈ Z, IsClosed ({z} : Set T)) : IsClosed Z := by
  letI : Finite Z := hf.to_subtype
  have h : (⋃ z : Z, ({z.1} : Set T)) = Z := by
    ext x
    simp
  rw [← h]
  exact isClosed_iUnion_of_finite fun z => hc z.1 z.2

private noncomputable def disjointTopRingIso {X : Scheme.{u}} {U V : X.Opens}
    (hSup : U ⊔ V = ⊤) (hInf : U ⊓ V = ⊥) :
    Γ(X, ⊤) ≅ CommRingCat.of (Γ(X, U) × Γ(X, V)) :=
  X.presheaf.mapIso (eqToIso hSup).op ≪≫
    (X.sheaf.isProductOfDisjoint U V hInf).conePointUniqueUpToIso
      (CommRingCat.prodFanIsLimit Γ(X, U) Γ(X, V))

private noncomputable def disjointTopUnit {X : Scheme.{u}} {U V : X.Opens}
    (hSup : U ⊔ V = ⊤) (hInf : U ⊓ V = ⊥) (a : Γ(X, U)ˣ) (b : Γ(X, V)ˣ) :
    Γ(X, ⊤)ˣ :=
  Units.map (disjointTopRingIso hSup hInf).inv.hom.toMonoidHom
    (MulEquiv.prodUnits.symm (a, b))

private theorem disjointTopUnit_left {X : Scheme.{u}} {U V : X.Opens}
    (hSup : U ⊔ V = ⊤) (hInf : U ⊓ V = ⊥) (a : Γ(X, U)ˣ) (b : Γ(X, V)ˣ) :
    Units.map (restrictScalar (le_top : U ≤ ⊤)).hom.toMonoidHom
      (disjointTopUnit hSup hInf a b) = a := by
  let e := (X.sheaf.isProductOfDisjoint U V hInf).conePointUniqueUpToIso
    (CommRingCat.prodFanIsLimit Γ(X, U) Γ(X, V))
  have h : e.inv ≫ restrictScalar (le_sup_left : U ≤ U ⊔ V) =
      (CommRingCat.prodFan Γ(X, U) Γ(X, V)).fst :=
    IsLimit.conePointUniqueUpToIso_inv_comp (X.sheaf.isProductOfDisjoint U V hInf)
      (CommRingCat.prodFanIsLimit Γ(X, U) Γ(X, V)) ⟨WalkingPair.left⟩
  have he : (disjointTopRingIso hSup hInf).inv ≫ restrictScalar (le_top : U ≤ ⊤) =
      (CommRingCat.prodFan Γ(X, U) Γ(X, V)).fst := by
    let z := (eqToIso hSup).op.inv
    let w := (homOfLE (le_top : U ≤ ⊤)).op
    have hm : X.presheaf.map z ≫ X.presheaf.map w = restrictScalar (le_sup_left : U ≤ U ⊔ V) :=
      (X.presheaf.map_comp z w).symm.trans (by rfl)
    exact (Category.assoc e.inv _ _).trans ((congrArg (e.inv ≫ ·) hm).trans h)
  apply Units.ext
  exact ConcreteCategory.congr_hom he (a.val, b.val)

private theorem disjointTopUnit_right {X : Scheme.{u}} {U V : X.Opens}
    (hSup : U ⊔ V = ⊤) (hInf : U ⊓ V = ⊥) (a : Γ(X, U)ˣ) (b : Γ(X, V)ˣ) :
    Units.map (restrictScalar (le_top : V ≤ ⊤)).hom.toMonoidHom
      (disjointTopUnit hSup hInf a b) = b := by
  let e := (X.sheaf.isProductOfDisjoint U V hInf).conePointUniqueUpToIso
    (CommRingCat.prodFanIsLimit Γ(X, U) Γ(X, V))
  have h : e.inv ≫ restrictScalar (le_sup_right : V ≤ U ⊔ V) =
      (CommRingCat.prodFan Γ(X, U) Γ(X, V)).snd :=
    IsLimit.conePointUniqueUpToIso_inv_comp (X.sheaf.isProductOfDisjoint U V hInf)
      (CommRingCat.prodFanIsLimit Γ(X, U) Γ(X, V)) ⟨WalkingPair.right⟩
  have he : (disjointTopRingIso hSup hInf).inv ≫ restrictScalar (le_top : V ≤ ⊤) =
      (CommRingCat.prodFan Γ(X, U) Γ(X, V)).snd := by
    let z := (eqToIso hSup).op.inv
    let w := (homOfLE (le_top : V ≤ ⊤)).op
    have hm : X.presheaf.map z ≫ X.presheaf.map w = restrictScalar (le_sup_right : V ≤ U ⊔ V) :=
      (X.presheaf.map_comp z w).symm.trans (by rfl)
    exact (Category.assoc e.inv _ _).trans ((congrArg (e.inv ≫ ·) hm).trans h)
  apply Units.ext
  exact ConcreteCategory.congr_hom he (a.val, b.val)

private noncomputable def laurentUnit (k : Type u) [Field k] : (LaurentPolynomial k)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

private theorem gmPoint_appTop_laurentUnit {k : Type u} [Field k] {A : CommRingCat.{u}}
    (r : k →+* A) (a : Aˣ) :
    Units.map (gmPoint r a).appTop.hom.toMonoidHom
      (Units.map (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv.hom.toMonoidHom
        (laurentUnit k)) = Units.map (Scheme.ΓSpecIso A).inv.hom.toMonoidHom a := by
  apply Units.ext
  let h := CommRingCat.ofHom (LaurentPolynomial.eval₂ r a)
  change (Spec.map h).appTop ((Scheme.ΓSpecIso _).inv (LaurentPolynomial.T 1)) =
    (Scheme.ΓSpecIso A).inv a.val
  have e := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality h) (LaurentPolynomial.T 1)
  change (Scheme.ΓSpecIso A).inv (LaurentPolynomial.eval₂ r a (LaurentPolynomial.T 1)) = _ at e
  rw [LaurentPolynomial.eval₂_T, zpow_one] at e
  exact e.symm

private theorem finLast_add_one (n : ℕ) : Fin.last (n + 1) + 1 = (0 : Fin (n + 2)) := by
  apply Fin.ext
  simp [Fin.val_add]

private theorem cycleUnit_eq {G : Type*} [Group G] {n : ℕ}
    (c : Fin (n + 2) → G) (a b : G)
    (hPath : ∀ i : Fin (n + 2), i.val < n + 1 → c i = c (i + 1))
    (hLast : c 0 * a = c (Fin.last (n + 1)) * b) : a = b := by
  have hc (m : ℕ) (hm : m < n + 2) : c ⟨m, hm⟩ = c 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      let i : Fin (n + 2) := ⟨m, by omega⟩
      have hNext : i + 1 = ⟨m + 1, hm⟩ := by
        apply Fin.ext
        exact Fin.val_add_one_of_lt' hm
      have hi : i.val < n + 1 := by
        change m < n + 1
        omega
      have hstep := hPath i hi
      rw [hNext] at hstep
      exact hstep.symm.trans (ih (by omega))
  exact mul_left_cancel (hLast.trans (congrArg (· * b) (hc (n + 1) (by omega))))

private theorem opensMap_final {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Opens.map f.base).Final := by
  constructor
  intro U
  let F := Opens.map f.base
  let t : StructuredArrow U F :=
    StructuredArrow.mk (Y := ⊤) (homOfLE (show U ≤ F.obj ⊤ by simp [F]))
  let right (a : StructuredArrow U F) : a ⟶ t :=
    StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _)
  exact @zigzag_isConnected _ _ ⟨t⟩ fun a b =>
    (Relation.ReflTransGen.single (show Zag a t from Or.inl ⟨right a⟩)).trans
      (Relation.ReflTransGen.single (show Zag t b from Or.inr ⟨right b⟩))

private noncomputable def pullbackStructureIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (structureModule Y) ≅ structureModule X := by
  haveI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  letI : (Opens.map f.base).Final := opensMap_final f
  let e := SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom
  have he : IsIso e := by
    rw [isIso_iff_coyoneda_map_bijective]
    intro M
    let adj := SheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom
    rw [← (adj.homEquiv _ _).bijective.of_comp_iff',
      ← (SheafOfModules.unitHomEquiv _).bijective.of_comp_iff']
    convert! (SheafOfModules.bijective_pushforwardSections f.toRingCatSheafHom M).comp
      (SheafOfModules.unitHomEquiv _).bijective
    ext h : 1
    dsimp only [Functor.comp_obj, Function.comp_apply]
    let φ := f.toRingCatSheafHom
    have he' : adj.homEquiv _ _ e = SheafOfModules.unitToPushforwardObjUnit φ :=
      SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit φ
    calc
      _ = ((SheafOfModules.pushforward φ).obj M).unitHomEquiv
          (SheafOfModules.unitToPushforwardObjUnit φ ≫ (SheafOfModules.pushforward φ).map h) := by
        apply congrArg (((SheafOfModules.pushforward φ).obj M).unitHomEquiv)
        exact (adj.homEquiv_naturality_right e h).trans
          (congrArg (fun v => v ≫ (SheafOfModules.pushforward φ).map h) he')
      _ = _ := (SheafOfModules.pushforwardSections_unitHomEquiv φ h).symm
  exact @asIso _ _ _ _ e he

private noncomputable def pullbackTrivialOfRange {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) {U : Y.Opens} (h : Set.range f ⊆ U)
    (e : M.restrict U.ι ≅ structureModule U.toScheme) :
    (Scheme.Modules.pullback f).obj M ≅ structureModule X := by
  let q := IsOpenImmersion.lift U.ι f (by simpa using h)
  have heq : q ≫ U.ι = f := IsOpenImmersion.lift_fac U.ι f _
  exact (Scheme.Modules.pullbackCongr heq.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp q U.ι).app M).symm ≪≫
    (Scheme.Modules.pullback q).mapIso
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm ≪≫ e) ≪≫
    pullbackStructureIso q

private noncomputable def openPushforwardSquare {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) :
    Scheme.Modules.pushforward (f ∣_ U) ⋙ Scheme.Modules.pushforward U.ι ≅
      Scheme.Modules.pushforward (f ⁻¹ᵁ U).ι ⋙ Scheme.Modules.pushforward f :=
  Scheme.Modules.pushforwardComp (f ∣_ U) U.ι ≪≫
    Scheme.Modules.pushforwardCongr (morphismRestrict_ι f U) ≪≫
    (Scheme.Modules.pushforwardComp (f ⁻¹ᵁ U).ι f).symm

private theorem openStructureBaseChange_mate_isIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) {M : Y.Modules} (p : M ⟶ openStructure U)
    [hp : IsIso (((Scheme.Modules.restrictAdjunction U.ι).homEquiv _ _).symm p)] :
    IsIso (((Scheme.Modules.restrictAdjunction (f ⁻¹ᵁ U).ι).homEquiv _ _).symm
      (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
        (p ≫ openStructureBaseChange f U))) := by
  let V := f ⁻¹ᵁ U
  let q := f ∣_ U
  let adjU := Scheme.Modules.restrictAdjunction U.ι
  let adjV := Scheme.Modules.restrictAdjunction V.ι
  let adjq := Scheme.Modules.pullbackPushforwardAdjunction q
  letI : (SheafOfModules.pushforward q.toRingCatSheafHom).IsRightAdjoint :=
    adjq.isRightAdjoint
  let adjf := Scheme.Modules.pullbackPushforwardAdjunction f
  let d := openPushforwardSquare f U
  let a := adjf.comp adjV
  let b := (adjU.comp adjq).ofNatIsoRight d
  let e := a.leftAdjointUniq b
  let p' := (adjU.homEquiv _ _).symm p
  let h := (Scheme.Modules.pullback q).map p' ≫ (pullbackStructureIso q).hom
  haveI : IsIso p' := inferInstance
  haveI : IsIso h := by dsimp only [h]; infer_instance
  have hb : b.homEquiv M (structureModule V.toScheme) h =
      p ≫ openStructureBaseChange f U := by
    dsimp only [b]
    rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
    change adjU.homEquiv _ _ (adjq.homEquiv _ _ h) ≫ d.hom.app _ = _
    have hq : adjq.homEquiv _ _ (pullbackStructureIso q).hom =
        SheafOfModules.unitToPushforwardObjUnit q.toRingCatSheafHom :=
      SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
    rw [show h = _ from rfl, adjq.homEquiv_naturality_left, hq]
    have hU := adjU.homEquiv_naturality_right p'
      (SheafOfModules.unitToPushforwardObjUnit q.toRingCatSheafHom)
    exact (congrArg (· ≫ d.hom.app (structureModule V.toScheme)) hU).trans
      ((Category.assoc _ _ _).trans
        (congrArg (· ≫ openStructureBaseChange f U) ((adjU.homEquiv _ _).apply_symm_apply p)))
  have he : a.homEquiv M (structureModule V.toScheme) (e.hom.app M ≫ h) =
      b.homEquiv M (structureModule V.toScheme) h := by
    rw [a.homEquiv_naturality_right,
      Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
  have hh : (a.homEquiv M (structureModule V.toScheme)).symm
      (p ≫ openStructureBaseChange f U) = e.hom.app M ≫ h := by
    apply (a.homEquiv M (structureModule V.toScheme)).injective
    exact ((a.homEquiv M (structureModule V.toScheme)).apply_symm_apply _).trans
      (hb.symm.trans he.symm)
  change IsIso ((a.homEquiv M (structureModule V.toScheme)).symm
      (p ≫ openStructureBaseChange f U))
  rw [hh]
  infer_instance

private theorem restrictAdjunction_symm_isIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] {M : Y.Modules} {N : X.Modules}
    (p : M ⟶ (Scheme.Modules.pushforward f).obj N)
    [hp : IsIso ((Scheme.Modules.restrictFunctor f).map p)] :
    IsIso (((Scheme.Modules.restrictAdjunction f).homEquiv _ _).symm p) := by
  rw [Adjunction.homEquiv_counit]
  infer_instance

set_option maxHeartbeats 600000 in
private noncomputable def gluedStructureBaseChangeIso {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U V : Y.Opens) (g : Γ((U ⊓ V).toScheme, ⊤)ˣ) (hUV : U ⊔ V = ⊤) :
    (Scheme.Modules.pullback f).obj (gluedStructure U V g) ≅
      gluedStructure (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) (gluedStructureBaseChangeUnit f g) := by
  let l := openStructureMap (inf_le_left : U ⊓ V ≤ U)
  let r := openStructureMap (inf_le_right : U ⊓ V ≤ V) ≫
    (Scheme.Modules.pushforward (U ⊓ V).ι).map (mulStructureIso g).hom
  let U' := f ⁻¹ᵁ U
  let V' := f ⁻¹ᵁ V
  let g' := gluedStructureBaseChangeUnit f g
  let l' := openStructureMap (inf_le_left : U' ⊓ V' ≤ U')
  let r' := openStructureMap (inf_le_right : U' ⊓ V' ≤ V') ≫
    (Scheme.Modules.pushforward (U' ⊓ V').ι).map (mulStructureIso g').hom
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let φ := gluedStructureBaseChangeHom f U V g
  have hl : φ ≫ pullback.fst l' r' =
      (adj.homEquiv _ _).symm (pullback.fst l r ≫ openStructureBaseChange f U) := by
    unfold φ gluedStructureBaseChangeHom
    apply pullback.lift_fst
  have hr : φ ≫ pullback.snd l' r' =
      (adj.homEquiv _ _).symm (pullback.snd l r ≫ openStructureBaseChange f V) := by
    unfold φ gluedStructureBaseChangeHom
    apply pullback.lift_snd
  have hu : IsIso ((Scheme.Modules.restrictFunctor U'.ι).map φ) := by
    have h0 : IsIso ((Scheme.Modules.restrictFunctor U.ι).map (pullback.fst l r)) :=
      gluedStructureLeft_restrict_isIso U V g
    have h1 := restrictAdjunction_symm_isIso U.ι (pullback.fst l r) (hp := h0)
    have h := openStructureBaseChange_mate_isIso f U (pullback.fst l r) (hp := h1)
    change IsIso (((Scheme.Modules.restrictAdjunction U'.ι).homEquiv _ _).symm
      ((adj.homEquiv _ _).symm (pullback.fst l r ≫ openStructureBaseChange f U))) at h
    let c := Scheme.Modules.restrictAdjunction U'.ι
    have h' := (congrArg (c.homEquiv _ _).symm hl).symm ▸ h
    change IsIso ((c.homEquiv _ _).symm (φ ≫ pullback.fst l' r')) at h'
    rw [Adjunction.homEquiv_counit] at h'
    let d := (Scheme.Modules.restrictFunctor U'.ι).map (pullback.fst l' r')
    let k := c.counit.app (structureModule U'.toScheme)
    have hmap := (Scheme.Modules.restrictFunctor U'.ι).map_comp φ (pullback.fst l' r')
    have eqm : (Scheme.Modules.restrictFunctor U'.ι).map (φ ≫ pullback.fst l' r') ≫ k =
        (Scheme.Modules.restrictFunctor U'.ι).map φ ≫ d ≫ k :=
      (congrArg (· ≫ k) hmap).trans (Category.assoc _ _ _)
    have h'' := eqm ▸ h'
    haveI : IsIso ((Scheme.Modules.restrictFunctor U'.ι).map (pullback.fst l' r')) :=
      gluedStructureLeft_restrict_isIso U' V' g'
    have hd : IsIso d := inferInstance
    have hk : IsIso k := inferInstance
    have hdk : IsIso (d ≫ k) := IsIso.comp_isIso' hd hk
    exact @IsIso.of_isIso_comp_right _ _ _ _ _
      ((Scheme.Modules.restrictFunctor U'.ι).map φ) (d ≫ k) hdk h''
  have hv : IsIso ((Scheme.Modules.restrictFunctor V'.ι).map φ) := by
    have h0 : IsIso ((Scheme.Modules.restrictFunctor V.ι).map (pullback.snd l r)) :=
      gluedStructureRight_restrict_isIso U V g
    have h1 := restrictAdjunction_symm_isIso V.ι (pullback.snd l r) (hp := h0)
    have h := openStructureBaseChange_mate_isIso f V (pullback.snd l r) (hp := h1)
    change IsIso (((Scheme.Modules.restrictAdjunction V'.ι).homEquiv _ _).symm
      ((adj.homEquiv _ _).symm (pullback.snd l r ≫ openStructureBaseChange f V))) at h
    let c := Scheme.Modules.restrictAdjunction V'.ι
    have h' := (congrArg (c.homEquiv _ _).symm hr).symm ▸ h
    change IsIso ((c.homEquiv _ _).symm (φ ≫ pullback.snd l' r')) at h'
    rw [Adjunction.homEquiv_counit] at h'
    let d := (Scheme.Modules.restrictFunctor V'.ι).map (pullback.snd l' r')
    let k := c.counit.app (structureModule V'.toScheme)
    have hmap := (Scheme.Modules.restrictFunctor V'.ι).map_comp φ (pullback.snd l' r')
    have eqm : (Scheme.Modules.restrictFunctor V'.ι).map (φ ≫ pullback.snd l' r') ≫ k =
        (Scheme.Modules.restrictFunctor V'.ι).map φ ≫ d ≫ k :=
      (congrArg (· ≫ k) hmap).trans (Category.assoc _ _ _)
    have h'' := eqm ▸ h'
    haveI : IsIso ((Scheme.Modules.restrictFunctor V'.ι).map (pullback.snd l' r')) :=
      gluedStructureRight_restrict_isIso U' V' g'
    have hd : IsIso d := inferInstance
    have hk : IsIso k := inferInstance
    have hdk : IsIso (d ≫ k) := IsIso.comp_isIso' hd hk
    exact @IsIso.of_isIso_comp_right _ _ _ _ _
      ((Scheme.Modules.restrictFunctor V'.ι).map φ) (d ≫ k) hdk h''
  refine @asIso _ _ _ _ φ (isIso_of_openCover φ (Bool.rec U' V') ?_ ?_)
  · intro x
    have hx : f x ∈ U ⊔ V := hUV.symm ▸ Opens.mem_top (f x)
    exact hx.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  · intro i
    cases i
    · exact hu
    · exact hv


private noncomputable def topUnitMap {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Γ(Y, ⊤)ˣ →* Γ(X, ⊤)ˣ :=
  Units.map f.appTop.hom.toMonoidHom

private noncomputable def appLEUnitMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) :
    Γ(Y, U)ˣ →* Γ(X, V)ˣ :=
  Units.map (f.appLE U V h).hom.toMonoidHom

private noncomputable def restrictUnit {X : Scheme.{u}} {U V : X.Opens} (e : U ≤ V) :
    Γ(X, V)ˣ →* Γ(X, U)ˣ :=
  Units.map (restrictScalar e).hom.toMonoidHom

private theorem topUnit_glue {X : Scheme.{u}} {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    {s t : Γ(X, ⊤)ˣ} (hu : restrictUnit (le_top : U ≤ ⊤) s = restrictUnit le_top t)
    (hv : restrictUnit (le_top : V ≤ ⊤) s = restrictUnit le_top t) : s = t := by
  apply Units.ext
  exact X.sheaf.eq_of_locally_eq₂ (homOfLE le_top) (homOfLE le_top) hUV.ge _ _
    (congrArg Units.val hu) (congrArg Units.val hv)

private theorem restrict_topUnitMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) (a : Γ(Y, ⊤)ˣ) :
    restrictUnit (le_top : V ≤ ⊤) (topUnitMap f a) =
      appLEUnitMap f U V h (restrictUnit (le_top : U ≤ ⊤) a) := by
  apply Units.ext
  change (f.appTop ≫ restrictScalar (le_top : V ≤ ⊤)) a.val =
    (restrictScalar (le_top : U ≤ ⊤) ≫ f.appLE U V h) a.val
  exact ConcreteCategory.congr_hom (f.map_appLE h (homOfLE le_top).op).symm a.val

private noncomputable def disjointTransition {X T : Scheme.{u}} (b : X ⟶ T)
    {P Q : X.Opens} (hs : P ⊔ Q = ⊤) (hi : P ⊓ Q = ⊥) (t : Γ(T, ⊤)ˣ) :
    Γ(X, ⊤)ˣ :=
  disjointTopUnit hs hi (appLEUnitMap b ⊤ P (by simp) t) 1

private theorem disjointTransition_natural {X X' T T' : Scheme.{u}}
    (f : X' ⟶ X) (b : X ⟶ T) (b' : X' ⟶ T') (e : T' ⟶ T)
    (hb : f ≫ b = b' ≫ e)
    {P Q : X.Opens} (hs : P ⊔ Q = ⊤) (hi : P ⊓ Q = ⊥)
    {P' Q' : X'.Opens} (hs' : P' ⊔ Q' = ⊤) (hi' : P' ⊓ Q' = ⊥)
    (hP : P' ≤ f ⁻¹ᵁ P) (hQ : Q' ≤ f ⁻¹ᵁ Q) (t : Γ(T, ⊤)ˣ) :
    topUnitMap f (disjointTransition b hs hi t) =
      disjointTransition b' hs' hi' (topUnitMap e t) := by
  apply topUnit_glue hs'
  · rw [restrict_topUnitMap f P P' hP]
    unfold disjointTransition
    rw [show ∀ (g h), restrictUnit le_top (disjointTopUnit hs hi g h) = g from
      disjointTopUnit_left hs hi,
      show ∀ (g h), restrictUnit le_top (disjointTopUnit hs' hi' g h) = g from
        disjointTopUnit_left hs' hi']
    apply Units.ext
    change (b.appLE ⊤ P (by simp) ≫ f.appLE P P' hP) t.val =
      (e.appTop ≫ b'.appLE ⊤ P' (by simp)) t.val
    have h₁ := Scheme.Hom.appLE_comp_appLE f b ⊤ P P' (by simp) hP
    have h₂ := Scheme.Hom.appLE_comp_appLE b' e ⊤ ⊤ P' (by simp) (by simp)
    have htop : e.appLE ⊤ ⊤ (by simp) = e.appTop := e.appLE_eq_app
    rw [htop] at h₂
    exact ConcreteCategory.congr_hom (h₁.trans (by rw [hb]; exact h₂.symm)) t.val
  · rw [restrict_topUnitMap f Q Q' hQ]
    unfold disjointTransition
    rw [show ∀ (g h), restrictUnit le_top (disjointTopUnit hs hi g h) = h from
      disjointTopUnit_right hs hi,
      show ∀ (g h), restrictUnit le_top (disjointTopUnit hs' hi' g h) = h from
        disjointTopUnit_right hs' hi']
    exact map_one _

private theorem disjointTransition_mul {X T : Scheme.{u}} (b : X ⟶ T)
    {P Q : X.Opens} (hs : P ⊔ Q = ⊤) (hi : P ⊓ Q = ⊥) (t v : Γ(T, ⊤)ˣ) :
    disjointTransition b hs hi (t * v) =
      disjointTransition b hs hi t * disjointTransition b hs hi v := by
  apply topUnit_glue hs
  · unfold disjointTransition
    rw [map_mul (restrictUnit _)]
    simp only [show ∀ (g h), restrictUnit le_top (disjointTopUnit hs hi g h) = g from
      disjointTopUnit_left hs hi, map_mul]
  · unfold disjointTransition
    rw [map_mul (restrictUnit _)]
    simp only [show ∀ (g h), restrictUnit le_top (disjointTopUnit hs hi g h) = h from
      disjointTopUnit_right hs hi, mul_one]

private noncomputable def gluedStructureBaseChangeIsoOfComparison {X Y : Scheme.{u}}
    (f : X ⟶ Y) {U V : Y.Opens} {U' V' : X.Opens}
    (hu : f ⁻¹ᵁ U = U') (hv : f ⁻¹ᵁ V = V') (hUV : U ⊔ V = ⊤)
    (e : (U' ⊓ V').toScheme ⟶ (U ⊓ V).toScheme)
    (he : e ≫ (U ⊓ V).ι = (U' ⊓ V').ι ≫ f)
    (g : Γ((U ⊓ V).toScheme, ⊤)ˣ) :
    (Scheme.Modules.pullback f).obj (gluedStructure U V g) ≅
      gluedStructure U' V' (topUnitMap e g) := by
  subst U'
  subst V'
  have he' : e = f ∣_ (U ⊓ V) := by
    apply (cancel_mono (U ⊓ V).ι).mp
    exact he.trans (morphismRestrict_ι f (U ⊓ V)).symm
  subst e
  exact gluedStructureBaseChangeIso f U V g hUV

private noncomputable def familyMap {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ FieldSpec k) {A : CommRingCat.{u}} (r : k →+* A) (a : Aˣ) :
    pullback p (affineBase r) ⟶ pullback p (gmToField k) :=
  pullback.map p (affineBase r) p (gmToField k) (𝟙 Y) (gmPoint r a)
    (𝟙 (FieldSpec k)) (by simp) (by
      rw [Category.comp_id]
      unfold affineBase gmPoint gmToField
      rw [← Spec.map_comp]
      congr 1
      ext b
      exact (LaurentPolynomial.eval₂_C r a b).symm)

private theorem familyMap_fst {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ FieldSpec k) {A : CommRingCat.{u}} (r : k →+* A) (a : Aˣ) :
    familyMap p r a ≫ pullback.fst p (gmToField k) = pullback.fst p (affineBase r) := by
  unfold familyMap pullback.map
  rw [pullback.lift_fst, Category.comp_id]

private theorem familyMap_snd {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ FieldSpec k) {A : CommRingCat.{u}} (r : k →+* A) (a : Aˣ) :
    familyMap p r a ≫ pullback.snd p (gmToField k) =
      pullback.snd p (affineBase r) ≫ gmPoint r a := by
  unfold familyMap pullback.map
  rw [pullback.lift_snd]

private theorem topUnitMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : Γ(Z, ⊤)ˣ) : topUnitMap (f ≫ g) a = topUnitMap f (topUnitMap g a) := by
  apply Units.ext
  rfl

private theorem topUnitMap_id {X : Scheme.{u}} (a : Γ(X, ⊤)ˣ) :
    topUnitMap (𝟙 X) a = a := by
  apply Units.ext
  exact ConcreteCategory.id_apply a.val

private theorem appLEUnitMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : Z.Opens) (V : Y.Opens) (W : X.Opens) (h₁ : V ≤ g ⁻¹ᵁ U) (h₂ : W ≤ f ⁻¹ᵁ V)
    (a : Γ(Z, U)ˣ) :
    appLEUnitMap f V W h₂ (appLEUnitMap g U V h₁ a) =
      appLEUnitMap (f ≫ g) U W (h₂.trans ((Opens.map f.base).map (homOfLE h₁)).le) a := by
  apply Units.ext
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE f g U V W h₁ h₂) a.val

private noncomputable def openUnitEquiv {X : Scheme.{u}} (U : X.Opens) :
    Γ(X, U)ˣ ≃* Γ(U.toScheme, ⊤)ˣ := by
  have h : U.ι ⁻¹ᵁ U = ⊤ := by
    ext z
    exact iff_true_intro z.2
  have hU : U ≤ U.ι.opensRange := by rw [Scheme.Opens.opensRange_ι]
  haveI : IsIso (U.ι.app U) := U.ι.isIso_app U hU
  let q := U.ι.appLE U ⊤ h.ge
  haveI : IsIso q := by
    change IsIso (U.ι.app U ≫ U.toScheme.presheaf.map (homOfLE h.ge).op)
    rw [show homOfLE h.ge = eqToHom h.symm from Subsingleton.elim _ _]
    infer_instance
  exact Units.mapEquiv (asIso q).commRingCatIsoToRingEquiv.toMulEquiv

private theorem openUnitEquiv_apply {X : Scheme.{u}} (U : X.Opens) (a : Γ(X, U)ˣ) :
    openUnitEquiv U a = appLEUnitMap U.ι U ⊤ (fun z _ => z.2) a := by
  apply Units.ext
  rfl

private theorem appLEUnitMap_hom_congr {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (e : f = g) (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U)
    (a : Γ(Y, U)ˣ) : appLEUnitMap f U V hf a = appLEUnitMap g U V hg a := by
  subst g
  rfl

private theorem openUnitEquiv_restrict {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V)
    (a : Γ(X, V)ˣ) :
    topUnitMap (X.homOfLE h) (openUnitEquiv V a) =
      openUnitEquiv U (restrictUnit h a) := by
  simp only [openUnitEquiv_apply]
  apply Units.ext
  change (V.ι.appLE V ⊤ (fun z _ => z.2) ≫ (X.homOfLE h).appTop) a.val =
    (restrictScalar h ≫ U.ι.appLE U ⊤ (fun z _ => z.2)) a.val
  have hh : (X.homOfLE h).appLE ⊤ ⊤ (by simp) = (X.homOfLE h).appTop :=
    (X.homOfLE h).appLE_eq_app
  rw [← hh]
  have he := Scheme.Hom.appLE_comp_appLE (X.homOfLE h) V.ι V ⊤ ⊤ (fun z _ => z.2) (by simp)
  have he' := U.ι.map_appLE (V := ⊤) (fun z _ => z.2) (homOfLE h).op
  have hh' : X.homOfLE h ≫ V.ι = U.ι := X.homOfLE_ι h
  refine (ConcreteCategory.congr_hom he a.val).trans ?_
  have hU : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ V := fun z _ => h z.2
  refine (congrArg Units.val (appLEUnitMap_hom_congr hh' V ⊤ _ hU a)).trans ?_
  exact ConcreteCategory.congr_hom he'.symm a.val

private theorem appLEUnitMap_restrict_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U) (a : Γ(Y, U)ˣ) :
    openUnitEquiv V (appLEUnitMap f U V h a) =
      appLEUnitMap (V.ι ≫ f) U ⊤ (fun z _ => h z.2) a := by
  rw [openUnitEquiv_apply]
  exact appLEUnitMap_comp V.ι f U V ⊤ h (fun z _ => z.2) a

private theorem exists_gluedTopUnit {X : Scheme.{u}} {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (a : Γ(X, U)ˣ) (b : Γ(X, V)ˣ)
    (h : restrictUnit (inf_le_left : U ⊓ V ≤ U) a =
      restrictUnit (inf_le_right : U ⊓ V ≤ V) b) :
    ∃ s : Γ(X, ⊤)ˣ, restrictUnit (le_top : U ≤ ⊤) s = a ∧
      restrictUnit (le_top : V ≤ ⊤) s = b := by
  have glue (a : Γ(X, U)) (b : Γ(X, V))
      (h : restrictScalar (inf_le_left : U ⊓ V ≤ U) a =
        restrictScalar (inf_le_right : U ⊓ V ≤ V) b) :
      ∃ s : Γ(X, ⊤), restrictScalar (le_top : U ≤ ⊤) s = a ∧
        restrictScalar (le_top : V ≤ ⊤) s = b := by
    let F := X.sheaf.objSupIsoProdEqLocus U V
    let y := F.inv ⟨(a, b), h⟩
    let s := X.presheaf.map (eqToHom hUV.symm).op y
    have hres (A : X.Opens) (hA : A ≤ U ⊔ V) :
        restrictScalar (hA.trans hUV.le) s = restrictScalar hA y := by
      change (X.presheaf.map (eqToHom hUV.symm).op ≫ X.presheaf.map (homOfLE _).op) y = _
      rw [← Functor.map_comp]
      rfl
    exact ⟨s, (hres U le_sup_left).trans (X.sheaf.objSupIsoProdEqLocus_inv_fst U V _),
      (hres V le_sup_right).trans (X.sheaf.objSupIsoProdEqLocus_inv_snd U V _)⟩
  obtain ⟨s, hu, hv⟩ := glue a.val b.val (congrArg Units.val h)
  have hi : restrictUnit (inf_le_left : U ⊓ V ≤ U) a⁻¹ =
      restrictUnit (inf_le_right : U ⊓ V ≤ V) b⁻¹ := by
    rw [map_inv, map_inv, h]
  obtain ⟨t, htu, htv⟩ := glue a.inv b.inv (congrArg Units.val hi)
  have hst : s * t = 1 := by
    apply X.sheaf.eq_of_locally_eq₂ (homOfLE (le_top : U ≤ ⊤)) (homOfLE (le_top : V ≤ ⊤)) hUV.ge
    · change restrictScalar (le_top : U ≤ ⊤) (s * t) = restrictScalar (le_top : U ≤ ⊤) 1
      rw [map_mul, map_one, hu, htu, Units.val_inv]
    · change restrictScalar (le_top : V ≤ ⊤) (s * t) = restrictScalar (le_top : V ≤ ⊤) 1
      rw [map_mul, map_one, hv, htv, Units.val_inv]
  exact ⟨Units.mkOfMulEqOne s t hst, Units.ext hu, Units.ext hv⟩

private theorem disjointTransition_of_range_left {X X' B : Scheme.{u}}
    (f : X' ⟶ X) (π : X ⟶ B) {P Q : X.Opens}
    (hs : P ⊔ Q = ⊤) (hi : P ⊓ Q = ⊥) (hP : ⊤ ≤ f ⁻¹ᵁ P) (t : Γ(B, ⊤)ˣ) :
    topUnitMap f (disjointTransition π hs hi t) = topUnitMap (f ≫ π) t := by
  have e (a : Γ(X', ⊤)ˣ) : restrictUnit (le_top : (⊤ : X'.Opens) ≤ ⊤) a = a := by
    apply Units.ext
    exact ConcreteCategory.congr_hom (X'.presheaf.map_id (op ⊤)) a.val
  have hh := restrict_topUnitMap f P ⊤ hP (disjointTransition π hs hi t)
  rw [e, show restrictUnit le_top (disjointTransition π hs hi t) =
    appLEUnitMap π ⊤ P (by simp) t from disjointTopUnit_left hs hi _ _] at hh
  exact hh.trans ((appLEUnitMap_comp f π ⊤ P ⊤ (by simp) hP t).trans
    (by apply Units.ext; exact ConcreteCategory.congr_hom (f ≫ π).appLE_eq_app t.val))

private theorem disjointTransition_of_range_right {X X' B : Scheme.{u}}
    (f : X' ⟶ X) (π : X ⟶ B) {P Q : X.Opens}
    (hs : P ⊔ Q = ⊤) (hi : P ⊓ Q = ⊥) (hQ : ⊤ ≤ f ⁻¹ᵁ Q) (t : Γ(B, ⊤)ˣ) :
    topUnitMap f (disjointTransition π hs hi t) = 1 := by
  have hh := restrict_topUnitMap f Q ⊤ hQ (disjointTransition π hs hi t)
  have e (a : Γ(X', ⊤)ˣ) : restrictUnit (le_top : (⊤ : X'.Opens) ≤ ⊤) a = a := by
    apply Units.ext
    exact ConcreteCategory.congr_hom (X'.presheaf.map_id (op ⊤)) a.val
  rw [e, show restrictUnit le_top (disjointTransition π hs hi t) =
    1 from disjointTopUnit_right hs hi _ _, map_one] at hh
  exact hh

private theorem appLEUnitMap_res_src {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U : Y.Opens} {V W : X.Opens} (h : V ≤ f ⁻¹ᵁ U) (e : W ≤ V) (a : Γ(Y, U)ˣ) :
    restrictUnit e (appLEUnitMap f U V h a) = appLEUnitMap f U W (e.trans h) a := by
  apply Units.ext
  exact ConcreteCategory.congr_hom (f.appLE_map h (homOfLE e).op) a.val

private theorem appLEUnitMap_res_tgt {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U V : Y.Opens} {W : X.Opens} (h : W ≤ f ⁻¹ᵁ U) (e : U ≤ V) (a : Γ(Y, V)ˣ) :
    appLEUnitMap f U W h (restrictUnit e a) =
      appLEUnitMap f V W (h.trans ((Opens.map f.base).map (homOfLE e)).le) a := by
  apply Units.ext
  exact ConcreteCategory.congr_hom (f.map_appLE h (homOfLE e).op) a.val

private theorem appLEUnitMap_top_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    (a : Γ(Y, ⊤)ˣ) : appLEUnitMap f ⊤ ⊤ (by simp) a = topUnitMap f a := by
  apply Units.ext
  exact ConcreteCategory.congr_hom f.appLE_eq_app a.val

private theorem section_on_pulled_overlap {X Y : Scheme.{u}} (f : X ⟶ Y)
    {W U : Y.Opens} (h : W ≤ U) (a : Γ(Y, U)ˣ) :
    openUnitEquiv (f ⁻¹ᵁ W)
      (restrictUnit (f.preimage_mono h) (appLEUnitMap f U (f ⁻¹ᵁ U) le_rfl a)) =
    topUnitMap (f ∣_ W) (topUnitMap (Y.homOfLE h) (openUnitEquiv U a)) := by
  rw [appLEUnitMap_res_src, appLEUnitMap_restrict_top, openUnitEquiv_restrict, openUnitEquiv_apply]
  let g := f ∣_ W
  calc
    _ = appLEUnitMap (g ≫ W.ι) U ⊤ (fun z _ => h (g z).2) a :=
      appLEUnitMap_hom_congr (morphismRestrict_ι f W).symm _ _ _ _ _
    _ = _ := by
      rw [← appLEUnitMap_comp g W.ι U ⊤ ⊤ (fun z _ => h z.2) (by simp)]
      rw [appLEUnitMap_top_top]
      exact congrArg (topUnitMap g) (appLEUnitMap_res_tgt W.ι
        (U := W) (V := U) (W := ⊤) (fun z _ => z.2) h a).symm

private theorem eval_restricted_unit {X B : Scheme.{u}} (e : B ⟶ X) (U : X.Opens)
    (h : ⊤ ≤ e ⁻¹ᵁ U) (s : Γ(X, ⊤)ˣ) :
    appLEUnitMap e U ⊤ h (restrictUnit (le_top : U ≤ ⊤) s) = topUnitMap e s := by
  rw [appLEUnitMap_res_tgt, appLEUnitMap_top_top]

private noncomputable def glueFst {X : Scheme.{u}} {U V : X.Opens}
    (g : Γ((U ⊓ V).toScheme, ⊤)ˣ) : gluedStructure U V g ⟶ openStructure U :=
  pullback.fst _ _

private noncomputable def glueSnd {X : Scheme.{u}} {U V : X.Opens}
    (g : Γ((U ⊓ V).toScheme, ⊤)ˣ) : gluedStructure U V g ⟶ openStructure V :=
  pullback.snd _ _

private noncomputable def openStructureScalar {X : Scheme.{u}} (U : X.Opens)
    (a : Γ(U.toScheme, ⊤)) : openStructure U ⟶ openStructure U :=
  (Scheme.Modules.pushforward U.ι).map (mulStructure a)

private theorem openStructureMap_scalar {X : Scheme.{u}} {U V : X.Opens}
    (h : U ≤ V) (a : Γ(V.toScheme, ⊤)) :
    openStructureScalar V a ≫ openStructureMap h =
      openStructureMap h ≫ openStructureScalar U ((X.homOfLE h).appTop a) := by
  apply Scheme.Modules.hom_ext
  intro A
  ext s
  let f := X.homOfLE h
  let B := V.ι ⁻¹ᵁ A
  let C := U.ι ⁻¹ᵁ A
  have he : C = f ⁻¹ᵁ B := by
    dsimp only [C, B, f]
    rw [← Scheme.Hom.comp_preimage, X.homOfLE_ι h]
  change f.appLE B C he.le ((show Γ(V.toScheme, B) from s) * restrictScalar le_top a) =
    f.appLE B C he.le s * restrictScalar le_top (f.appTop a)
  rw [map_mul]
  congr 1
  exact ConcreteCategory.congr_hom (f.map_appLE he.le (homOfLE le_top).op) a

private theorem scalar_change_of_iso {X : Scheme.{u}} (U : X.Opens)
    {F G : X.Modules} (e : F ≅ G) (p : F ⟶ openStructure U) (q : G ⟶ openStructure U)
    (hp : IsIso ((Scheme.Modules.restrictFunctor U.ι).map p))
    (hq : IsIso ((Scheme.Modules.restrictFunctor U.ι).map q)) :
    ∃ a : Γ(U.toScheme, ⊤)ˣ, e.hom ≫ q = p ≫ openStructureScalar U a.val := by
  let adj := Scheme.Modules.restrictAdjunction U.ι
  let p' := (adj.homEquiv _ _).symm p
  let q' := (adj.homEquiv _ _).symm q
  haveI : IsIso p' := restrictAdjunction_symm_isIso U.ι p (hp := hp)
  haveI : IsIso q' := restrictAdjunction_symm_isIso U.ι q (hp := hq)
  let aut := (asIso p').symm ≪≫ (Scheme.Modules.restrictFunctor U.ι).mapIso e ≪≫ asIso q'
  refine ⟨structureIsoScalar aut, ?_⟩
  have hsca : aut.hom = mulStructure (structureIsoScalar aut).val := structure_hom_is_mul _
  change e.hom ≫ q = p ≫ (Scheme.Modules.pushforward U.ι).map (mulStructure _)
  rw [← hsca]
  apply (adj.homEquiv _ _).symm.injective
  have hl := adj.homEquiv_naturality_left_symm (Y := structureModule U.toScheme) e.hom q
  have hr := adj.homEquiv_naturality_right_symm p aut.hom
  refine hl.trans (Eq.trans ?_ hr.symm)
  change (Scheme.Modules.restrictFunctor U.ι).map e.hom ≫ q' = p' ≫ aut.hom
  simp [aut, Category.assoc]

private theorem gluedStructure_iso_transition {X : Scheme.{u}} (U V : X.Opens)
    (g h : Γ((U ⊓ V).toScheme, ⊤)ˣ) (e : gluedStructure U V g ≅ gluedStructure U V h) :
    ∃ (a : Γ(U.toScheme, ⊤)ˣ) (b : Γ(V.toScheme, ⊤)ˣ),
      topUnitMap (X.homOfLE inf_le_left) a * g =
        topUnitMap (X.homOfLE inf_le_right) b * h := by
  let W := U ⊓ V
  let l := openStructureMap (inf_le_left : W ≤ U)
  let r := openStructureMap (inf_le_right : W ≤ V)
  let m (s : Γ(W.toScheme, ⊤)) := openStructureScalar W s
  obtain ⟨a, ha⟩ := scalar_change_of_iso U e (glueFst g) (glueFst h)
    (gluedStructureLeft_restrict_isIso U V g) (gluedStructureLeft_restrict_isIso U V h)
  obtain ⟨b, hb⟩ := scalar_change_of_iso V e (glueSnd g) (glueSnd h)
    (gluedStructureRight_restrict_isIso U V g) (gluedStructureRight_restrict_isIso U V h)
  let a' : Γ(W.toScheme, ⊤) := (X.homOfLE (inf_le_left : W ≤ U)).appTop a.val
  let b' : Γ(W.toScheme, ⊤) := (X.homOfLE (inf_le_right : W ≤ V)).appTop b.val
  have hc (u : Γ(W.toScheme, ⊤)ˣ) : glueFst u ≫ l = glueSnd u ≫ r ≫ m u.val :=
    pullback.condition
      (f := l) (g := r ≫ m u.val)
  have hh : glueSnd g ≫ r ≫ m g.val ≫ m a' = glueSnd g ≫ r ≫ m b' ≫ m h.val := calc
    _ = (glueFst g ≫ l) ≫ m a' := by rw [hc g, Category.assoc, Category.assoc]
    _ = (glueFst g ≫ openStructureScalar U a.val) ≫ l := by
      exact ((congrArg (glueFst g ≫ ·) (openStructureMap_scalar (inf_le_left : W ≤ U) a.val)).symm).trans
        (Category.assoc _ _ _).symm
    _ = e.hom ≫ glueFst h ≫ l := by rw [← ha, Category.assoc]
    _ = e.hom ≫ glueSnd h ≫ r ≫ m h.val := by rw [hc h]
    _ = (glueSnd g ≫ openStructureScalar V b.val) ≫ r ≫ m h.val := by
      rw [← hb, Category.assoc]
    _ = _ := by
      have hmap := openStructureMap_scalar (inf_le_right : W ≤ V) b.val
      have h := congrArg (fun v => glueSnd g ≫ v ≫ m h.val) hmap
      simpa only [Category.assoc] using h
  let H : Γ(V.toScheme, V.ι ⁻¹ᵁ W) := 1
  haveI : IsIso ((glueSnd g).app W) :=
    gluedStructureRight_app_isIso U V g W inf_le_right
  obtain ⟨s, hs⟩ := (ConcreteCategory.isIso_iff_bijective ((glueSnd g).app W)).mp
    inferInstance |>.2 H
  have hr : r.app W H = (1 : Γ(W.toScheme, W.ι ⁻¹ᵁ W)) := by
    let f := X.homOfLE (inf_le_right : W ≤ V)
    have he : W.ι ⁻¹ᵁ W ≤ f ⁻¹ᵁ (V.ι ⁻¹ᵁ W) := by
      rw [← Scheme.Hom.comp_preimage, X.homOfLE_ι]
    exact (f.appLE _ _ he).hom.map_one
  have hv := ConcreteCategory.congr_hom (congrArg (fun z => Scheme.Modules.Hom.app z W) hh) s
  change (m a').app W ((m g.val).app W (r.app W ((glueSnd g).app W s))) =
    (m h.val).app W ((m b').app W (r.app W ((glueSnd g).app W s))) at hv
  rw [hs, hr] at hv
  change (1 * restrictScalar (le_top : W.ι ⁻¹ᵁ W ≤ ⊤) g.val) *
        restrictScalar (le_top : W.ι ⁻¹ᵁ W ≤ ⊤) a' =
      (1 * restrictScalar (le_top : W.ι ⁻¹ᵁ W ≤ ⊤) b') *
        restrictScalar (le_top : W.ι ⁻¹ᵁ W ≤ ⊤) h.val at hv
  simp only [one_mul, ← map_mul, mul_comm g.val a'] at hv
  have heq : W.ι ⁻¹ᵁ W = ⊤ := by
    ext z
    exact iff_true_intro z.2
  haveI : IsIso (restrictScalar (le_top : W.ι ⁻¹ᵁ W ≤ ⊤)) := by
    change IsIso (W.toScheme.presheaf.map (homOfLE (le_top : W.ι ⁻¹ᵁ W ≤ ⊤)).op)
    have he : homOfLE (le_top : W.ι ⁻¹ᵁ W ≤ ⊤) = eqToHom heq := Subsingleton.elim _ _
    rw [he]
    infer_instance
  refine ⟨a, b, Units.ext ?_⟩
  exact (ConcreteCategory.isIso_iff_bijective
    (restrictScalar (le_top : W.ι ⁻¹ᵁ W ≤ ⊤))).mp inferInstance |>.1 hv

open scoped MonoidalCategory TensorProduct in
private noncomputable def openStructureMul {X : Scheme.{u}} (U : X.Opens) :
    PresheafOfModules.Monoidal.tensorObj (R := X.sheaf.obj)
      (openStructure U).val (openStructure U).val ⟶ (openStructure U).val where
  app A := by
    let R : CommRingCat := X.sheaf.obj.obj A
    let S := Γ(U.toScheme, U.ι ⁻¹ᵁ A.unop)
    let M : ModuleCat R := (openStructure U).val.obj A
    change (M ⊗ M : ModuleCat R) ⟶ M
    let v (x : M) : S := x
    refine ModuleCat.MonoidalCategory.tensorLift (fun x y => (show M from v x * v y)) ?_ ?_ ?_ ?_
    · intro x y z
      exact add_mul (v x) (v y) (v z)
    · intro a x y
      let a' : S := U.ι.app A.unop a
      change (a' * v x) * v y = a' * (v x * v y)
      exact mul_assoc _ _ _
    · intro x y z
      exact mul_add (v x) (v y) (v z)
    · intro a x y
      let a' : S := U.ι.app A.unop a
      change v x * (a' * v y) = a' * (v x * v y)
      exact mul_left_comm _ _ _
  naturality {A B} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    let f := U.toScheme.presheaf.map ((Opens.map U.ι.base).map i.unop).op
    let x' : Γ(U.toScheme, U.ι ⁻¹ᵁ A.unop) := x
    let y' : Γ(U.toScheme, U.ι ⁻¹ᵁ A.unop) := y
    change f x' * f y' = f (x' * y')
    exact (f.hom.map_mul x' y').symm

private theorem gluedStructure_pair {X : Scheme.{u}} (U V : X.Opens)
    (g : Γ((U ⊓ V).toScheme, ⊤)ˣ) (A : X.Opens) (s : Γ(gluedStructure U V g, A)) :
    let l := openStructureMap (inf_le_left : U ⊓ V ≤ U)
    let r := openStructureMap (inf_le_right : U ⊓ V ≤ V)
    let m := (Scheme.Modules.pushforward (U ⊓ V).ι).map (mulStructureIso g).hom
    (l.app A ((pullback.fst l (r ≫ m)).app A s) :
      Γ((U ⊓ V).toScheme, (U ⊓ V).ι ⁻¹ᵁ A)) =
      (show Γ((U ⊓ V).toScheme, (U ⊓ V).ι ⁻¹ᵁ A) from
        r.app A ((pullback.snd l (r ≫ m)).app A s)) *
        restrictScalar (le_top : (U ⊓ V).ι ⁻¹ᵁ A ≤ ⊤) g.val := by
  intro l r m
  have h := ConcreteCategory.congr_hom
    (congrArg (fun z => Scheme.Modules.Hom.app z A)
      (pullback.condition (f := l) (g := r ≫ m))) s
  exact h

open scoped MonoidalCategory TensorProduct in
private noncomputable def gluedStructureTensorPresheafHom {X : Scheme.{u}} (U V : X.Opens)
    (g h : Γ((U ⊓ V).toScheme, ⊤)ˣ) :
    PresheafOfModules.Monoidal.tensorObj (R := X.sheaf.obj)
      (gluedStructure U V g).val (gluedStructure U V h).val ⟶
      (gluedStructure U V (g * h)).val := by
  let W := U ⊓ V
  let l := openStructureMap (inf_le_left : W ≤ U)
  let r := openStructureMap (inf_le_right : W ≤ V)
  let m (a : Γ(W.toScheme, ⊤)ˣ) :=
    (Scheme.Modules.pushforward W.ι).map (mulStructureIso a).hom
  let P := PresheafOfModules.Monoidal.tensorObj (R := X.sheaf.obj)
    (gluedStructure U V g).val (gluedStructure U V h).val
  let a : P ⟶ (openStructure U).val :=
    PresheafOfModules.Monoidal.tensorHom (pullback.fst l (r ≫ m g)).val
      (pullback.fst l (r ≫ m h)).val ≫ openStructureMul U
  let b : P ⟶ (openStructure V).val :=
    PresheafOfModules.Monoidal.tensorHom (pullback.snd l (r ≫ m g)).val
      (pullback.snd l (r ≫ m h)).val ≫ openStructureMul V
  let F := SheafOfModules.forget X.ringCatSheaf
  change P ⟶ F.obj (pullback l (r ≫ m (g * h)))
  have hc : a ≫ F.map l = b ≫ F.map (r ≫ m (g * h)) := by
    ext A : 1
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    let A' := A.unop
    let xU : Γ(U.toScheme, U.ι ⁻¹ᵁ A') := (pullback.fst l (r ≫ m g)).app A' x
    let yU : Γ(U.toScheme, U.ι ⁻¹ᵁ A') := (pullback.fst l (r ≫ m h)).app A' y
    let xV : Γ(V.toScheme, V.ι ⁻¹ᵁ A') := (pullback.snd l (r ≫ m g)).app A' x
    let yV : Γ(V.toScheme, V.ι ⁻¹ᵁ A') := (pullback.snd l (r ≫ m h)).app A' y
    let res := restrictScalar (le_top : W.ι ⁻¹ᵁ A' ≤ ⊤)
    change (l.app A' (xU * yU) : Γ(W.toScheme, W.ι ⁻¹ᵁ A')) =
      (show Γ(W.toScheme, W.ι ⁻¹ᵁ A') from r.app A' (xV * yV)) * res (g.val * h.val)
    have hl (s t : Γ(U.toScheme, U.ι ⁻¹ᵁ A')) :
        (l.app A' (s * t) : Γ(W.toScheme, W.ι ⁻¹ᵁ A')) =
          (show Γ(W.toScheme, W.ι ⁻¹ᵁ A') from l.app A' s) *
            (show Γ(W.toScheme, W.ι ⁻¹ᵁ A') from l.app A' t) := by
      let q := X.homOfLE (inf_le_left : W ≤ U)
      have e : W.ι ⁻¹ᵁ A' ≤ q ⁻¹ᵁ (U.ι ⁻¹ᵁ A') := by
        rw [← Scheme.Hom.comp_preimage, X.homOfLE_ι]
      let f := q.appLE (U.ι ⁻¹ᵁ A') (W.ι ⁻¹ᵁ A') e
      change f.hom (s * t) = f.hom s * f.hom t
      exact f.hom.map_mul s t
    have hr (s t : Γ(V.toScheme, V.ι ⁻¹ᵁ A')) :
        (r.app A' (s * t) : Γ(W.toScheme, W.ι ⁻¹ᵁ A')) =
          (show Γ(W.toScheme, W.ι ⁻¹ᵁ A') from r.app A' s) *
            (show Γ(W.toScheme, W.ι ⁻¹ᵁ A') from r.app A' t) := by
      let q := X.homOfLE (inf_le_right : W ≤ V)
      have e : W.ι ⁻¹ᵁ A' ≤ q ⁻¹ᵁ (V.ι ⁻¹ᵁ A') := by
        rw [← Scheme.Hom.comp_preimage, X.homOfLE_ι]
      let f := q.appLE (V.ι ⁻¹ᵁ A') (W.ι ⁻¹ᵁ A') e
      change f.hom (s * t) = f.hom s * f.hom t
      exact f.hom.map_mul s t
    have hx : (l.app A' xU : Γ(W.toScheme, W.ι ⁻¹ᵁ A')) = (show Γ(W.toScheme, W.ι ⁻¹ᵁ A') from r.app A' xV) * res g.val :=
      gluedStructure_pair U V g A' x
    have hy : (l.app A' yU : Γ(W.toScheme, W.ι ⁻¹ᵁ A')) = (show Γ(W.toScheme, W.ι ⁻¹ᵁ A') from r.app A' yV) * res h.val :=
      gluedStructure_pair U V h A' y
    rw [hl, hr, hx, hy, map_mul]
    let α : Γ(W.toScheme, W.ι ⁻¹ᵁ A') := r.app A' xV
    let β : Γ(W.toScheme, W.ι ⁻¹ᵁ A') := r.app A' yV
    change (α * res g.val) * (β * res h.val) = (α * β) * (res g.val * res h.val)
    ac_rfl
  exact (F.map_isPullback (IsPullback.of_hasPullback l (r ≫ m (g * h)))).lift a b hc


open scoped MonoidalCategory TensorProduct in
private theorem gluedStructureTensorPresheafHom_fst {X : Scheme.{u}} (U V : X.Opens)
    (g h : Γ((U ⊓ V).toScheme, ⊤)ˣ) :
    gluedStructureTensorPresheafHom U V g h ≫ (glueFst (g * h)).val =
      PresheafOfModules.Monoidal.tensorHom (glueFst g).val (glueFst h).val ≫
        openStructureMul U := by
  unfold gluedStructureTensorPresheafHom glueFst
  apply IsPullback.lift_fst

open scoped MonoidalCategory TensorProduct in
private theorem gluedStructureTensorPresheafHom_snd {X : Scheme.{u}} (U V : X.Opens)
    (g h : Γ((U ⊓ V).toScheme, ⊤)ˣ) :
    gluedStructureTensorPresheafHom U V g h ≫ (glueSnd (g * h)).val =
      PresheafOfModules.Monoidal.tensorHom (glueSnd g).val (glueSnd h).val ≫
        openStructureMul V := by
  unfold gluedStructureTensorPresheafHom glueSnd
  apply IsPullback.lift_snd

open scoped MonoidalCategory TensorProduct in
set_option maxHeartbeats 750000 in
private theorem openStructureMul_app_isIso {X : Scheme.{u}} (U A : X.Opens) (hA : A ≤ U) :
    IsIso ((openStructureMul U).app (op A)) := by
  let R : CommRingCat := Γ(X, A)
  let M : ModuleCat R := (openStructure U).val.obj (op A)
  let q : ModuleCat.of R R ⟶ M :=
    ConcreteCategory.ofHom (C := ModuleCat R)
      (X := ModuleCat.of R R) (Y := M)
      { toFun := fun x => (show M from U.ι.app A (show Γ(X, A) from x))
        map_add' := fun x y => (U.ι.app A).hom.map_add x y
        map_smul' := fun x y => (U.ι.app A).hom.map_mul x y }
  have hU : A ≤ U.ι.opensRange := by simpa only [Scheme.Opens.opensRange_ι] using hA
  haveI : IsIso (U.ι.app A) := U.ι.isIso_app A hU
  haveI : IsIso q := by
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (U.ι.app A).hom
    exact (ConcreteCategory.isIso_iff_bijective (U.ι.app A)).mp inferInstance
  let e : (ModuleCat.of R R ⊗ M : ModuleCat R) ≅ M := λ_ M
  have he : (q ⊗ₘ 𝟙 M) ≫ (openStructureMul U).app (op A) = e.hom := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    rfl
  haveI : IsIso (q ⊗ₘ 𝟙 M) := inferInstance
  haveI : IsIso ((q ⊗ₘ 𝟙 M) ≫ (openStructureMul U).app (op A)) :=
    he.symm ▸ inferInstanceAs (IsIso e.hom)
  exact IsIso.of_isIso_comp_left (q ⊗ₘ 𝟙 M) _

private theorem isIso_stalk_of_isIso_app_below {X : Scheme.{u}}
    {F G : TopCat.Presheaf AddCommGrpCat.{u} (X : TopCat)} (p : F ⟶ G) (x : X)
    (U : X.Opens) (hx : x ∈ U)
    (hp : ∀ A ≤ U, IsIso (p.app (op A))) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map p) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hb (A : X.Opens) (hA : A ≤ U) := (ConcreteCategory.isIso_iff_bijective _).mp (hp A hA)
  constructor
  · intro s t hst
    obtain ⟨B, hBU, hxB, b, rfl⟩ := F.exists_le_germ_eq s hx
    obtain ⟨C, _, hxC, c, rfl⟩ := F.exists_le_germ_eq t hx
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply] at hst
    obtain ⟨D, hxD, iB, iC, hd⟩ := G.germ_eq x hxB hxC _ _ hst
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← p.naturality,
      ← p.naturality, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hd
    have h := (hb D (iB.le.trans hBU)).1 hd
    exact (F.germ_res_apply iB x hxD b).symm.trans
      ((congrArg (F.germ D x hxD) h).trans (F.germ_res_apply iC x hxD c))
  · intro s
    obtain ⟨A, hAU, hxA, a, rfl⟩ := G.exists_le_germ_eq s hx
    obtain ⟨b, hb⟩ := (hb A hAU).2 a
    refine ⟨F.germ A x hxA b, ?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hb]

open scoped MonoidalCategory TensorProduct in
set_option maxHeartbeats 750000 in
private noncomputable def gluedStructureTensorIso {X : Scheme.{u}} (U V : X.Opens)
    (hUV : U ⊔ V = ⊤) (g h : Γ((U ⊓ V).toScheme, ⊤)ˣ) :
    tensorModules (gluedStructure U V g) (gluedStructure U V h) ≅ gluedStructure U V (g * h) := by
  let P := PresheafOfModules.Monoidal.tensorObj (R := X.sheaf.obj)
    (gluedStructure U V g).val (gluedStructure U V h).val
  let p : P ⟶ _ := gluedStructureTensorPresheafHom U V g h
  let α := 𝟙 X.ringCatSheaf.obj
  let m := (PresheafOfModules.sheafificationHomEquiv α).symm p
  let F := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  have hApp (A : X.Opens) (hA : A ≤ U ∨ A ≤ V) : IsIso ((F.map p).app (op A)) := by
    letI : MonoidalCategory (ModuleCat (X.ringCatSheaf.obj.obj (op A))) :=
      ModuleCat.monoidalCategory (R := X.sheaf.obj.obj (op A))
    have hU (hA : A ≤ U) : IsIso (p.app (op A)) := by
      as_aux_lemma =>
        let Q := PresheafOfModules.evaluation X.ringCatSheaf.obj (op A)
        let a := (glueFst g).val.app (op A)
        let b := (glueFst h).val.app (op A)
        have ha : IsIso ((forget₂ _ AddCommGrpCat).map a) :=
          gluedStructureLeft_app_isIso U V g A hA
        have hb : IsIso ((forget₂ _ AddCommGrpCat).map b) :=
          gluedStructureLeft_app_isIso U V h A hA
        haveI : IsIso a := isIso_of_reflects_iso a (forget₂ _ AddCommGrpCat)
        haveI : IsIso b := isIso_of_reflects_iso b (forget₂ _ AddCommGrpCat)
        have ht : IsIso (a ⊗ₘ b) := inferInstance
        have hm : IsIso ((openStructureMul U).app (op A)) := openStructureMul_app_isIso U A hA
        have hp := Q.congr_map (gluedStructureTensorPresheafHom_fst U V g h)
        change p.app (op A) ≫ (glueFst (g * h)).val.app (op A) =
          (a ⊗ₘ b) ≫ (openStructureMul U).app (op A) at hp
        haveI : IsIso ((forget₂ _ AddCommGrpCat).map ((glueFst (g * h)).val.app (op A))) :=
          gluedStructureLeft_app_isIso U V (g * h) A hA
        have hproj : IsIso ((glueFst (g * h)).val.app (op A)) :=
          isIso_of_reflects_iso ((glueFst (g * h)).val.app (op A)) (forget₂ _ AddCommGrpCat)
        have hcomp : IsIso (p.app (op A) ≫ (glueFst (g * h)).val.app (op A)) :=
          hp.symm ▸ IsIso.comp_isIso' ht hm
        exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hproj hcomp
    have hV (hA : A ≤ V) : IsIso (p.app (op A)) := by
      as_aux_lemma =>
        let Q := PresheafOfModules.evaluation X.ringCatSheaf.obj (op A)
        let a := (glueSnd g).val.app (op A)
        let b := (glueSnd h).val.app (op A)
        haveI : IsIso ((forget₂ _ AddCommGrpCat).map a) :=
          gluedStructureRight_app_isIso U V g A hA
        haveI : IsIso ((forget₂ _ AddCommGrpCat).map b) :=
          gluedStructureRight_app_isIso U V h A hA
        haveI : IsIso a := isIso_of_reflects_iso a (forget₂ _ AddCommGrpCat)
        haveI : IsIso b := isIso_of_reflects_iso b (forget₂ _ AddCommGrpCat)
        have ht : IsIso (a ⊗ₘ b) := inferInstance
        have hm : IsIso ((openStructureMul V).app (op A)) := openStructureMul_app_isIso V A hA
        have hp := Q.congr_map (gluedStructureTensorPresheafHom_snd U V g h)
        change p.app (op A) ≫ (glueSnd (g * h)).val.app (op A) =
          (a ⊗ₘ b) ≫ (openStructureMul V).app (op A) at hp
        haveI : IsIso ((forget₂ _ AddCommGrpCat).map ((glueSnd (g * h)).val.app (op A))) :=
          gluedStructureRight_app_isIso U V (g * h) A hA
        have hproj : IsIso ((glueSnd (g * h)).val.app (op A)) :=
          isIso_of_reflects_iso ((glueSnd (g * h)).val.app (op A)) (forget₂ _ AddCommGrpCat)
        have hcomp : IsIso (p.app (op A) ≫ (glueSnd (g * h)).val.app (op A)) :=
          hp.symm ▸ IsIso.comp_isIso' ht hm
        exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hproj hcomp
    let G := forget₂ (ModuleCat (X.ringCatSheaf.obj.obj (op A))) AddCommGrpCat
    change IsIso (G.map (p.app (op A)))
    exact (G.mapIso (@asIso _ _ _ _ (p.app (op A)) (hA.elim hU hV))).isIso_hom
  let S := SheafOfModules.toSheaf X.ringCatSheaf
  haveI hm : IsIso (S.map m) := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
    intro x
    let T := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    have hx : x ∈ U ⊔ V := hUV.symm ▸ Opens.mem_top x
    haveI hp : IsIso (T.map (F.map p)) := hx.elim
      (fun hxU => isIso_stalk_of_isIso_app_below _ x U hxU fun A hA => hApp A (Or.inl hA))
      (fun hxV => isIso_stalk_of_isIso_app_below _ x V hxV fun A hA => hApp A (Or.inr hA))
    have he := PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def α m
    have hpm : (PresheafOfModules.sheafificationHomEquiv α) m = p :=
      Equiv.apply_symm_apply _ _
    rw [hpm] at he
    change F.map p = CategoryTheory.toSheafify _ P.presheaf ≫ (S.map m).hom at he
    haveI hh : IsIso (T.map (CategoryTheory.toSheafify _ P.presheaf)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat P.presheaf
    have hc := (T.congr_map he).trans
      (T.map_comp (CategoryTheory.toSheafify _ P.presheaf) (S.map m).hom)
    exact @IsIso.of_isIso_comp_left _ _ _ _ _
      (T.map (CategoryTheory.toSheafify _ P.presheaf))
      (T.map (S.map m).hom) hh (hc ▸ hp)
  have hm' : IsIso m := isIso_of_reflects_iso m S
  exact @asIso _ _ _ _ m hm'


open scoped MonoidalCategory in
private noncomputable def tensorModulesMapIso {X : Scheme.{u}} {M N M' N' : X.Modules}
    (a : M ≅ M') (b : N ≅ N') : tensorModules M N ≅ tensorModules M' N' := by
  letI : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.sheaf.obj)
  exact (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).mapIso
    (MonoidalCategory.tensorIso ((SheafOfModules.forget X.ringCatSheaf).mapIso a)
      ((SheafOfModules.forget X.ringCatSheaf).mapIso b))

private theorem vanishingSubscheme_isReduced {X : Scheme.{u}} (D : Closeds X) :
    AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal D).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal D
  letI (U : I.subschemeCover.openCover.I₀) :
      AlgebraicGeometry.IsReduced (I.subschemeCover.openCover.X U) := by
    let U' : X.affineOpens := U
    change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Γ(X, U'.1) ⧸ I.ideal U')))
    rw [affine_isReduced_iff, ← Ideal.isRadical_iff_quotient_reduced]
    change ((Scheme.IdealSheafData.vanishingIdeal D).ideal U').IsRadical
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  exact AlgebraicGeometry.IsReduced.of_openCover I.subscheme I.subschemeCover.openCover

private theorem vanishingSubscheme_isIntegral {X : Scheme.{u}} (D : Closeds X)
    (hD : IsIrreducible (D : Set X)) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal D).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal D
  have hr : Set.range I.subschemeι = (D : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal D
  refine (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨?_, vanishingSubscheme_isReduced D⟩
  apply I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
  rw [hr]
  exact isIrreducible_iff_irreducibleSpace.mp hD

private theorem proper_integral_appTop_isIso {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ FieldSpec k) [IsProper f] : IsIso f.appTop := by
  let i := Scheme.ΓSpecIso (CommRingCat.of k)
  have h : IsIso (i.inv ≫ f.appTop) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact IsAlgClosed.ringHom_bijective_of_isIntegral _
      (RingHom.IsIntegral.trans i.inv.hom f.appTop.hom
        (i.inv.hom.isIntegral_of_surjective i.symm.commRingCatIsoToRingEquiv.surjective)
        (isIntegral_appTop_of_universallyClosed f))
  haveI := h
  exact IsIso.of_isIso_comp_left i.inv f.appTop

private theorem appTop_baseChange_isIso {k : Type u} [Field k] {Y : Scheme.{u}}
    [CompactSpace Y] [QuasiSeparatedSpace Y] (p : Y ⟶ FieldSpec k) [IsIso p.appTop]
    {A : CommRingCat.{u}} (r : k →+* A) :
    IsIso (pullback.snd p (affineBase r)).appTop := by
  let f := affineBase r
  let H := IsPullback.of_hasPullback p f
  haveI : Flat f := inferInstance
  have e : (⊤ : (pullback p f).Opens) =
      pullback.fst p f ⁻¹ᵁ ⊤ ⊓ pullback.snd p f ⁻¹ᵁ ⊤ := by simp
  have h := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H
    (US := ⊤) (UT := ⊤) (UX := ⊤) (by simp) (by simp) e
    (isAffineOpen_top (FieldSpec k)) (isAffineOpen_top (Spec A))
    isCompact_univ isQuasiSeparated_univ
  have hp := (isIso_pushoutSection_iff H (by simp) (by simp) e).mp h
  have happ (S T : Scheme.{u}) (g : S ⟶ T) :
      g.appLE ⊤ ⊤ (by simp) = g.appTop := g.appLE_eq_app
  rw [happ, happ, happ, happ] at hp
  exact hp.isIso_inr_of_isIso inferInstance

end OMA.S_mo_489220

set_option maxHeartbeats 3000000 in
open OMA.S_mo_489220 in
theorem OMA.solution : type_of% @OMA.S_mo_489220.main := by
  intro k _ _ X p hSmooth hProjective n x hx hxClosed C hC hIrreducible hCurve hLoop
  classical
  haveI : IsProper p := proper_over_field hProjective
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : CompactSpace X := (quasiCompact_iff_compactSpace p).mp inferInstance
  haveI : IsNoetherian X := ⟨⟩
  let I := reducedUnionIdeal C
  let Y := I.subscheme
  let j : Y ⟶ X := I.subschemeι
  let pY : Y ⟶ FieldSpec k := j ≫ p
  let Z := pullback pY (gmToField k)
  let f : Z ⟶ X := pullback.fst pY (gmToField k) ≫ j
  have hj : Set.range j = ⋃ i, (C i : Set X) := by
    change Set.range I.subschemeι = _
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
  let D : Set X := C 0
  let E : Set X := otherCurves C 0
  have hD : IsClosed D := (C 0).isClosed
  have hE : IsClosed E := isClosed_iUnion_of_finite fun i => (C i).isClosed
  have hx0DE : x 0 ∈ D ∩ E := by
    refine ⟨(hLoop 0).1, Set.mem_iUnion.mpr ⟨⟨Fin.last (n + 1), ?_⟩, ?_⟩⟩
    · intro h
      have hv := congrArg Fin.val h
      simp at hv
    · simpa only [finLast_add_one] using (hLoop (Fin.last (n + 1))).2
  have hx1DE : x 1 ∈ D ∩ E :=
    ⟨by simpa only [zero_add] using (hLoop 0).2,
      Set.mem_iUnion.mpr ⟨⟨1, by intro h; have hv := congrArg Fin.val h; simp at hv⟩, (hLoop 1).1⟩⟩
  have hDE : ∀ z : Z, f z ∈ D ∪ E := by
    intro z
    have hz : f z ∈ Set.range j := ⟨pullback.fst pY (gmToField k) z, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hj ▸ hz)
    by_cases hi0 : i = 0
    · exact Or.inl (by simpa only [hi0] using hi)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hi0⟩, hi⟩)
  obtain ⟨hFin, hClosed⟩ := curve_intersection hC hIrreducible hCurve 0
  let B : Set X := (D ∩ E) \ {x 0}
  have hB : IsClosed B :=
    closed_of_finite_closed_points (hFin.subset Set.diff_subset) fun z hz => hClosed z hz.1
  let U : Z.Opens := f ⁻¹ᵁ ⟨{x 0}ᶜ, (hxClosed 0).isOpen_compl⟩
  let V : Z.Opens := f ⁻¹ᵁ ⟨Bᶜ, hB.isOpen_compl⟩
  have hUV : U ⊔ V = ⊤ := by
    ext z
    change (f z ∉ ({x 0} : Set X) ∨ f z ∉ B) ↔ True
    simp only [iff_true]
    by_cases h : f z ∈ ({x 0} : Set X)
    · exact Or.inr fun hz => hz.2 h
    · exact Or.inl h
  let W := U ⊓ V
  let P : W.toScheme.Opens := (W.ι ≫ f) ⁻¹ᵁ ⟨Eᶜ, hE.isOpen_compl⟩
  let Q : W.toScheme.Opens := (W.ι ≫ f) ⁻¹ᵁ ⟨Dᶜ, hD.isOpen_compl⟩
  have hPQsup : P ⊔ Q = ⊤ := by
    ext z
    change (f z.1 ∉ E ∨ f z.1 ∉ D) ↔ True
    simp only [iff_true]
    by_cases he : f z.1 ∈ E
    · exact Or.inr fun hd => z.2.2 ⟨⟨hd, he⟩, z.2.1⟩
    · exact Or.inl he
  have hPQinf : P ⊓ Q = ⊥ := by
    ext z
    change (f z.1 ∉ E ∧ f z.1 ∉ D) ↔ False
    exact iff_false_intro fun hz => (hDE z.1).elim hz.2 hz.1
  let t : Γ(Gm k, ⊤)ˣ :=
    Units.map (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv.hom.toMonoidHom
      (laurentUnit k)
  let tP : Γ(W.toScheme, P)ˣ :=
    Units.map ((W.ι ≫ pullback.snd pY (gmToField k)).appLE ⊤ P
      (by simp)).hom.toMonoidHom t
  let g := disjointTopUnit hPQsup hPQinf tP 1
  let L := gluedStructure U V g
  have hx1 : x 1 ∈ Set.range j := by
    rw [hj]
    exact Set.mem_iUnion.mpr ⟨1, (hLoop 1).1⟩
  obtain ⟨y, hy⟩ := hx1
  have hyclosed : IsClosed ({y} : Set Y) := by
    have heq : j ⁻¹' ({x 1} : Set X) = {y} := by
      ext y'
      simp [← hy, j.isClosedEmbedding.injective.eq_iff]
    rw [← heq]
    exact (hxClosed 1).preimage j.continuous
  let s := pointOfClosedPoint pY y hyclosed
  have hs : s ≫ pY = 𝟙 (FieldSpec k) := pointOfClosedPoint_comp pY y hyclosed
  refine ⟨s, hs, L, gluedStructure_isLineBundle hUV g, ?_, ?_⟩
  · let e : Gm k ⟶ Z :=
      pullback.lift (gmToField k ≫ s) (𝟙 (Gm k)) (by simp [Category.assoc, hs])
    have he : Set.range e ⊆ U := by
      rintro _ ⟨z, rfl⟩
      have hz : f (e z) = x 1 := by
        change (e ≫ pullback.fst pY (gmToField k) ≫ j) z = x 1
        rw [← Category.assoc, Scheme.Hom.comp_apply]
        have hef : e ≫ pullback.fst pY (gmToField k) = gmToField k ≫ s :=
          pullback.lift_fst _ _ _
        rw [hef, Scheme.Hom.comp_apply]
        change j (pointOfClosedPoint pY y hyclosed _) = x 1
        rw [pointOfClosedPoint_apply, hy]
      change f (e z) ∉ ({x 0} : Set X)
      rw [hz, Set.mem_singleton_iff]
      intro heq
      have heq' := congrArg Fin.val (hx heq)
      simp at heq'
    exact ⟨pullbackTrivialOfRange e L he (gluedStructureLeft U V g)⟩
  as_aux_lemma =>
    intro A r a b
    let Z' := pullback pY (affineBase r)
    let f' : Z' ⟶ X := pullback.fst pY (affineBase r) ≫ j
    let U' : Z'.Opens := f' ⁻¹ᵁ ⟨{x 0}ᶜ, (hxClosed 0).isOpen_compl⟩
    let V' : Z'.Opens := f' ⁻¹ᵁ ⟨Bᶜ, hB.isOpen_compl⟩
    let W' := U' ⊓ V'
    let P' : W'.toScheme.Opens := (W'.ι ≫ f') ⁻¹ᵁ ⟨Eᶜ, hE.isOpen_compl⟩
    let Q' : W'.toScheme.Opens := (W'.ι ≫ f') ⁻¹ᵁ ⟨Dᶜ, hD.isOpen_compl⟩
    let F (c : Aˣ) : Z' ⟶ Z := familyMap pY r c
    have hf' (c : Aˣ) : F c ≫ f = f' := by
      simp only [F, f, f', ← Category.assoc, familyMap_fst]
    have hu (c : Aˣ) : F c ⁻¹ᵁ U = U' := by
      dsimp only [U, U']
      rw [← Scheme.Hom.comp_preimage, hf']
    have hv (c : Aˣ) : F c ⁻¹ᵁ V = V' := by
      dsimp only [V, V']
      rw [← Scheme.Hom.comp_preimage, hf']
    have hw (c : Aˣ) : F c ⁻¹ᵁ W = W' := by
      change (F c ⁻¹ᵁ U) ⊓ (F c ⁻¹ᵁ V) = U' ⊓ V'
      rw [hu, hv]
    have hUV' : U' ⊔ V' = ⊤ := by
      have hh := congrArg (fun A : Z.Opens => F a ⁻¹ᵁ A) hUV
      change (F a ⁻¹ᵁ U) ⊔ (F a ⁻¹ᵁ V) = ⊤ at hh
      simpa only [hu, hv] using hh
    have hfw (c : Aˣ) : Set.range (W'.ι ≫ F c) ⊆ Set.range W.ι := by
      have he : Set.range W.ι = (W : Set Z) := by
        rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι]
      rw [he]
      rintro _ ⟨z, rfl⟩
      change z.val ∈ F c ⁻¹ᵁ W
      exact (hw c).ge z.property
    let fw (c : Aˣ) : W'.toScheme ⟶ W.toScheme :=
      IsOpenImmersion.lift W.ι (W'.ι ≫ F c) (hfw c)
    have hfwι (c : Aˣ) : fw c ≫ W.ι = W'.ι ≫ F c := IsOpenImmersion.lift_fac _ _ _
    have hfW (c : Aˣ) : fw c ≫ W.ι ≫ f = W'.ι ≫ f' := by
      rw [← Category.assoc, hfwι, Category.assoc, hf']
    have hp' (c : Aˣ) : fw c ⁻¹ᵁ P = P' := by
      dsimp only [P, P']
      rw [← Scheme.Hom.comp_preimage, hfW]
    have hq' (c : Aˣ) : fw c ⁻¹ᵁ Q = Q' := by
      dsimp only [Q, Q']
      rw [← Scheme.Hom.comp_preimage, hfW]
    have hPQsup' : P' ⊔ Q' = ⊤ := by
      have hh := congrArg (fun A : W.toScheme.Opens => fw a ⁻¹ᵁ A) hPQsup
      change (fw a ⁻¹ᵁ P) ⊔ (fw a ⁻¹ᵁ Q) = ⊤ at hh
      simpa only [hp', hq'] using hh
    have hPQinf' : P' ⊓ Q' = ⊥ := by
      have hh := congrArg (fun A : W.toScheme.Opens => fw a ⁻¹ᵁ A) hPQinf
      change (fw a ⁻¹ᵁ P) ⊓ (fw a ⁻¹ᵁ Q) = ⊥ at hh
      simpa only [hp', hq'] using hh
    let B' := W'.ι ≫ pullback.snd pY (affineBase r)
    let t' (c : Aˣ) := Units.map (Scheme.ΓSpecIso A).inv.hom.toMonoidHom c
    let g' (c : Aˣ) : Γ(W'.toScheme, ⊤)ˣ := disjointTransition B' hPQsup' hPQinf' (t' c)
    have hgb (c : Aˣ) : topUnitMap (fw c) g = g' c := by
      have hh : fw c ≫ (W.ι ≫ pullback.snd pY (gmToField k)) = B' ≫ gmPoint r c := by
        rw [← Category.assoc, hfwι, Category.assoc]
        change W'.ι ≫ familyMap pY r c ≫ pullback.snd pY (gmToField k) = _
        rw [familyMap_snd, ← Category.assoc]
      have eq := disjointTransition_natural _ _ _ _ hh hPQsup hPQinf hPQsup' hPQinf'
        (hp' c).ge (hq' c).ge t
      change topUnitMap (fw c) g =
        disjointTransition B' hPQsup' hPQinf' (topUnitMap (gmPoint r c) t) at eq
      rw [show topUnitMap (gmPoint r c) t = t' c from gmPoint_appTop_laurentUnit r c] at eq
      exact eq
    let specialization (c : Aˣ) :
        familyAtUnit L r c ≅ gluedStructure U' V' (g' c) :=
      (gluedStructureBaseChangeIsoOfComparison (F c) (hu c) (hv c) hUV
        (fw c) (hfwι c) g) ≪≫ eqToIso (congrArg (gluedStructure U' V') (hgb c))
    have g'mul : g' (a * b) = g' a * g' b := by
      change disjointTransition B' hPQsup' hPQinf'
        (Units.map (Scheme.ΓSpecIso A).inv.hom.toMonoidHom (a * b)) = _
      rw [map_mul, disjointTransition_mul]
    constructor
    · exact ⟨specialization (a * b) ≪≫
        eqToIso (congrArg (gluedStructure U' V') g'mul) ≪≫
        (gluedStructureTensorIso U' V' hUV' (g' a) (g' b)).symm ≪≫
        tensorModulesMapIso (specialization a).symm (specialization b).symm⟩
    · rintro ⟨eqFamily⟩
      as_aux_lemma =>
        let J (i : Fin (n + 2)) := Scheme.IdealSheafData.vanishingIdeal (C i)
        let T (i : Fin (n + 2)) := (J i).subscheme
        let jT (i : Fin (n + 2)) : T i ⟶ X := (J i).subschemeι
        let pT (i : Fin (n + 2)) : T i ⟶ FieldSpec k := jT i ≫ p
        let d (i : Fin (n + 2)) : T i ⟶ Y := Scheme.IdealSheafData.inclusion
          (show I ≤ J i from Scheme.IdealSheafData.vanishingIdeal_antimono
            (show C i ≤ ⟨⋃ j, (C j : Set X), isClosed_iUnion_of_finite (fun j => (C j).isClosed)⟩ from
              fun _ hz => Set.mem_iUnion.mpr ⟨i, hz⟩))
        have hd (i : Fin (n + 2)) : d i ≫ j = jT i :=
          Scheme.IdealSheafData.inclusion_subschemeι _
        have hdp (i : Fin (n + 2)) : d i ≫ pY = pT i := by
          change d i ≫ j ≫ p = _
          rw [← Category.assoc, hd]
        let S (i : Fin (n + 2)) := pullback (pT i) (affineBase r)
        let π (i : Fin (n + 2)) : S i ⟶ Spec A := pullback.snd _ _
        let q (i : Fin (n + 2)) : S i ⟶ Z' :=
          pullback.map (pT i) (affineBase r) pY (affineBase r)
            (d i) (𝟙 _) (𝟙 _) (by rw [hdp, Category.comp_id]) (by simp)
        have hqf (i : Fin (n + 2)) : q i ≫ f' = pullback.fst _ _ ≫ jT i := by
          change q i ≫ pullback.fst _ _ ≫ j = _
          rw [← Category.assoc]
          have hh : q i ≫ pullback.fst pY (affineBase r) =
              pullback.fst (pT i) (affineBase r) ≫ d i := by unfold q pullback.map; rw [pullback.lift_fst]
          rw [hh, Category.assoc, hd]
        have hqπ (i : Fin (n + 2)) : q i ≫ pullback.snd pY (affineBase r) = π i := by
          unfold q π pullback.map; rw [pullback.lift_snd, Category.comp_id]
        have hRange (i : Fin (n + 2)) : Set.range (jT i) = C i := by
          rw [Scheme.IdealSheafData.range_subschemeι]
          exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
        have hqC (i : Fin (n + 2)) (z : S i) : f' (q i z) ∈ (C i : Set X) := by
          change (q i ≫ f') z ∈ _
          rw [hqf, ← hRange]
          exact ⟨_, rfl⟩
        have hπ (i : Fin (n + 2)) : IsIso (π i).appTop := by
          haveI : IsIntegral (T i) := vanishingSubscheme_isIntegral (C i) (hIrreducible i)
          haveI : IsProper (pT i) := inferInstanceAs (IsProper (jT i ≫ p))
          haveI : IsIso (pT i).appTop := proper_integral_appTop_isIso (pT i)
          haveI : CompactSpace (T i) := QuasiCompact.compactSpace_of_compactSpace (pT i)
          haveI : QuasiSeparatedSpace (T i) := quasiSeparatedSpace_of_quasiSeparated (pT i)
          exact appTop_baseChange_isIso (pT i) r
        have hMarked (i j' : Fin (n + 2)) (h : x j' ∈ (C i : Set X)) :
            ∃ s : FieldSpec k ⟶ T i, s ≫ pT i = 𝟙 _ ∧
              ∀ z : FieldSpec k, jT i (s z) = x j' := by
          rw [← hRange] at h
          obtain ⟨yT, hyT⟩ := h
          have hcl : IsClosed ({yT} : Set (T i)) := by
            have hset : jT i ⁻¹' ({x j'} : Set X) = {yT} := by
              ext y'
              simp [← hyT, (jT i).isClosedEmbedding.injective.eq_iff]
            rw [← hset]
            exact (hxClosed j').preimage (jT i).continuous
          haveI : LocallyOfFiniteType (pT i) := inferInstance
          refine ⟨pointOfClosedPoint (pT i) yT hcl, pointOfClosedPoint_comp _ _ _, ?_⟩
          intro z
          rw [pointOfClosedPoint_apply, hyT]
        choose m hm hmX using hMarked
        let e (i l : Fin (n + 2)) (h : x l ∈ (C i : Set X)) : Spec A ⟶ S i :=
          pullback.lift (affineBase r ≫ m i l h) (𝟙 _) (by rw [Category.assoc, hm]; simp)
        have heπ (i l : Fin (n + 2)) (h : x l ∈ (C i : Set X)) : e i l h ≫ π i = 𝟙 _ :=
          pullback.lift_snd _ _ _
        have hex (i l : Fin (n + 2)) (h : x l ∈ (C i : Set X)) (z : Spec A) :
            f' (q i (e i l h z)) = x l := by
          change (e i l h ≫ q i ≫ f') z = _
          rw [hqf, ← Category.assoc]
          have hh : e i l h ≫ pullback.fst (pT i) (affineBase r) = affineBase r ≫ m i l h :=
            pullback.lift_fst _ _ _
          rw [hh, Category.assoc, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
          exact hmX i l h _
        have heq (i j' l : Fin (n + 2)) (hi : x l ∈ (C i : Set X)) (hj' : x l ∈ (C j' : Set X)) :
            e i l hi ≫ q i = e j' l hj' ≫ q j' := by
          as_aux_lemma =>
            apply pullback.hom_ext
            · have hh (i : Fin (n + 2)) (h : x l ∈ (C i : Set X)) :
                  e i l h ≫ q i ≫ pullback.fst pY (affineBase r) = affineBase r ≫ m i l h ≫ d i := by
                have hq' : q i ≫ pullback.fst pY (affineBase r) =
                    pullback.fst (pT i) (affineBase r) ≫ d i := by unfold q pullback.map; rw [pullback.lift_fst]
                rw [hq', ← Category.assoc]
                rw [show e i l h ≫ pullback.fst (pT i) (affineBase r) = affineBase r ≫ m i l h
                  from pullback.lift_fst _ _ _, Category.assoc]
              have heq' : m i l hi ≫ d i = m j' l hj' ≫ d j' := by
                apply (cancel_mono j).mp
                rw [Category.assoc, Category.assoc, hd, hd]
                apply ext_of_apply_closedPoint_eq p
                · rw [Category.assoc]
                  exact hm i l hi
                · rw [Category.assoc]
                  exact hm j' l hj'
                · exact (hmX i l hi _).trans (hmX j' l hj' _).symm
              rw [Category.assoc, Category.assoc, hh, hh, heq']
            · rw [Category.assoc, Category.assoc, hqπ, hqπ, heπ, heπ]
        obtain ⟨u, v, huv⟩ := gluedStructure_iso_transition U' V' (g' a) (g' b)
          ((specialization a).symm ≪≫ eqFamily ≪≫ specialization b)
        let u' := (openUnitEquiv U').symm u
        let v' := (openUnitEquiv V').symm v
        let Ui (i : Fin (n + 2)) := q i ⁻¹ᵁ U'
        let Vi (i : Fin (n + 2)) := q i ⁻¹ᵁ V'
        let Wi (i : Fin (n + 2)) := Ui i ⊓ Vi i
        let ρ (i : Fin (n + 2)) : (Wi i).toScheme ⟶ W'.toScheme := q i ∣_ W'
        have hρ (i : Fin (n + 2)) : ρ i ≫ W'.ι = (Wi i).ι ≫ q i :=
          morphismRestrict_ι (q i) W'
        have hρπ (i : Fin (n + 2)) : ρ i ≫ B' = (Wi i).ι ≫ π i := by
          change ρ i ≫ W'.ι ≫ pullback.snd pY (affineBase r) = _
          rw [← Category.assoc, hρ, Category.assoc, hqπ]
        have hρx (i : Fin (n + 2)) (z : (Wi i).toScheme) : f' ((ρ i z).val) = f' (q i z.val) := by
          have hh := congrArg (fun f : (Wi i).toScheme ⟶ Z' => f z) (hρ i)
          exact congrArg (fun z : Z' => f' z) hh
        let delta (i : Fin (n + 2)) (c : Aˣ) : Γ(S i, ⊤)ˣ :=
          if i = 0 then topUnitMap (π i) (t' c) else 1
        have hDelta (i : Fin (n + 2)) (c : Aˣ) :
            topUnitMap (ρ i) (g' c) = topUnitMap (Wi i).ι (delta i c) := by
          by_cases hi : i = 0
          · have hP : ⊤ ≤ ρ i ⁻¹ᵁ P' := by
              intro z _
              change f' (ρ i z).val ∉ E
              have hD' : f' (ρ i z).val ∈ D := by
                change f' (ρ i z).val ∈ (C 0 : Set X)
                rw [hρx, ← hi]
                exact hqC i z.val
              intro hE'
              exact (ρ i z).2.2 ⟨⟨hD', hE'⟩, (ρ i z).2.1⟩
            dsimp only [g', delta]
            rw [if_pos hi, disjointTransition_of_range_left _ _ _ _ hP, hρπ, topUnitMap_comp]
          · have hQ : ⊤ ≤ ρ i ⁻¹ᵁ Q' := by
              intro z _
              change f' (ρ i z).val ∉ D
              have hE' : f' (ρ i z).val ∈ E := by
                rw [hρx]
                exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hqC i z.val⟩
              intro hD'
              exact (ρ i z).2.2 ⟨⟨hD', hE'⟩, (ρ i z).2.1⟩
            dsimp only [g', delta]
            rw [if_neg hi, disjointTransition_of_range_right _ _ _ _ hQ, map_one]
        have hlocal (i : Fin (n + 2)) :
            ∃ s : Γ(S i, ⊤)ˣ,
              restrictUnit (le_top : Ui i ≤ ⊤) s = appLEUnitMap (q i) U' (Ui i) le_rfl u' ∧
              restrictUnit (le_top : Vi i ≤ ⊤) s * restrictUnit le_top (delta i a) =
                appLEUnitMap (q i) V' (Vi i) le_rfl v' * restrictUnit le_top (delta i b) := by
          as_aux_lemma =>
            have hcover : Ui i ⊔ Vi i = ⊤ := by
              have hh := congrArg (fun U : Z'.Opens => q i ⁻¹ᵁ U) hUV'
              exact hh
            let ui := appLEUnitMap (q i) U' (Ui i) le_rfl u'
            let vi := appLEUnitMap (q i) V' (Vi i) le_rfl v'
            let va := restrictUnit (le_top : Vi i ≤ ⊤) (delta i a)
            let vb := restrictUnit (le_top : Vi i ≤ ⊤) (delta i b)
            have hcond : restrictUnit (inf_le_left : Wi i ≤ Ui i) ui =
                restrictUnit (inf_le_right : Wi i ≤ Vi i) (vi * vb * va⁻¹) := by
              apply (openUnitEquiv (Wi i)).injective
              have he := congrArg (topUnitMap (ρ i)) huv
              rw [map_mul, map_mul, hDelta, hDelta] at he
              have huEq := section_on_pulled_overlap (q i) (inf_le_left : W' ≤ U') u'
              have hvEq := section_on_pulled_overlap (q i) (inf_le_right : W' ≤ V') v'
              change openUnitEquiv (Wi i) (restrictUnit inf_le_left ui) = _ at huEq
              change openUnitEquiv (Wi i) (restrictUnit inf_le_right vi) = _ at hvEq
              rw [show openUnitEquiv U' u' = u from (openUnitEquiv U').apply_symm_apply u] at huEq
              rw [show openUnitEquiv V' v' = v from (openUnitEquiv V').apply_symm_apply v] at hvEq
              have hconstant (c : Aˣ) : openUnitEquiv (Wi i)
                  (restrictUnit (inf_le_right : Wi i ≤ Vi i) (restrictUnit le_top (delta i c))) =
                    topUnitMap (Wi i).ι (delta i c) := by
                rw [show restrictUnit (inf_le_right : Wi i ≤ Vi i) (restrictUnit le_top (delta i c)) =
                  restrictUnit (le_top : Wi i ≤ ⊤) (delta i c) from by
                    apply Units.ext
                    let f := homOfLE (le_top : Vi i ≤ ⊤)
                    let g := homOfLE (inf_le_right : Wi i ≤ Vi i)
                    exact ConcreteCategory.congr_hom ((S i).presheaf.map_comp f.op g.op).symm
                      (delta i c).val]
                rw [openUnitEquiv_apply]
                exact appLEUnitMap_res_tgt (Wi i).ι (U := Wi i) (V := ⊤) (W := ⊤)
                  (fun z _ => z.2) le_top (delta i c) |>.trans
                  (appLEUnitMap_top_top (Wi i).ι (delta i c))
              simp only [map_mul, map_inv, huEq, hvEq, va, vb, hconstant]
              exact eq_mul_inv_of_mul_eq he
            obtain ⟨s, hsU, hsV⟩ := exists_gluedTopUnit hcover ui (vi * vb * va⁻¹) hcond
            refine ⟨s, hsU, ?_⟩
            change restrictUnit (le_top : Vi i ≤ ⊤) s * va = vi * vb
            rw [hsV, inv_mul_cancel_right]
        choose σ hσU hσV using hlocal
        let c (i : Fin (n + 2)) : Γ(Spec A, ⊤)ˣ :=
          letI := hπ i
          Units.map (inv (π i).appTop).hom.toMonoidHom (σ i)
        have hc (i j' : Fin (n + 2)) (h : x j' ∈ (C i : Set X)) :
            topUnitMap (e i j' h) (σ i) = c i := by
          letI := hπ i
          have hi : (π i).appTop ≫ (e i j' h).appTop = 𝟙 _ := by
            rw [← Scheme.Hom.comp_appTop, heπ]
            rfl
          have hh : (e i j' h).appTop = inv (π i).appTop := by
            apply (cancel_epi (π i).appTop).mp
            exact hi.trans (IsIso.hom_inv_id _).symm
          exact congrArg (fun f : Γ(S i, ⊤) ⟶ Γ(Spec A, ⊤) =>
            Units.map f.hom.toMonoidHom (σ i)) hh
        have hpath (i : Fin (n + 2)) (hi : i.val < n + 1) : c i = c (i + 1) := by
          as_aux_lemma =>
            have hnz : i + 1 ≠ (0 : Fin (n + 2)) := by
              intro hh
              have hval := Fin.val_add_one_of_lt' (show i.val + 1 < n + 2 by omega)
              rw [hh] at hval
              simp at hval
            have ev (j' : Fin (n + 2)) (h : x (i + 1) ∈ (C j' : Set X)) :
                c j' = appLEUnitMap (e j' (i + 1) h ≫ q j') U' ⊤
                  (fun z _ => by
                    change f' (q j' (e j' (i + 1) h z)) ∉ ({x 0} : Set X)
                    rw [hex, Set.mem_singleton_iff]
                    exact fun eq => hnz (hx eq)) u' := by
              have hmem : ⊤ ≤ e j' (i + 1) h ⁻¹ᵁ Ui j' := by
                intro z _
                change f' (q j' (e j' (i + 1) h z)) ∉ ({x 0} : Set X)
                rw [hex, Set.mem_singleton_iff]
                exact fun eq => hnz (hx eq)
              rw [← hc j' (i + 1) h, ← eval_restricted_unit _ _ hmem, hσU]
              exact appLEUnitMap_comp _ _ _ _ _ le_rfl hmem _
            exact (ev i (hLoop i).2).trans
              ((appLEUnitMap_hom_congr (heq i (i+1) (i+1) (hLoop i).2 (hLoop (i+1)).1)
                _ _ _ _ _).trans (ev (i + 1) (hLoop (i + 1)).1).symm)
        let l := Fin.last (n + 1)
        have hl : l ≠ 0 := by intro eq; have hv := congrArg Fin.val eq; simp [l] at hv
        have hll : x 0 ∈ (C l : Set X) := by simpa only [l, finLast_add_one] using (hLoop l).2
        have evV (i : Fin (n + 2)) (h : x 0 ∈ (C i : Set X)) :
            c i * topUnitMap (e i 0 h) (delta i a) =
              appLEUnitMap (e i 0 h ≫ q i) V' ⊤
                (fun z _ => by
                  change f' (q i (e i 0 h z)) ∉ B
                  rw [hex]
                  exact fun hh => hh.2 rfl) v' *
                topUnitMap (e i 0 h) (delta i b) := by
          as_aux_lemma =>
            have hmem : ⊤ ≤ e i 0 h ⁻¹ᵁ Vi i := by
              intro z _
              change f' (q i (e i 0 h z)) ∉ B
              rw [hex]
              exact fun hh => hh.2 rfl
            have hh := congrArg (appLEUnitMap (e i 0 h) (Vi i) ⊤ hmem) (hσV i)
            simp only [map_mul, eval_restricted_unit, hc, appLEUnitMap_comp] at hh
            exact hh
        have h0 := evV 0 (hLoop 0).1
        have hlast := evV l hll
        have hDelta0 (c : Aˣ) : topUnitMap (e 0 0 (hLoop 0).1) (delta 0 c) = t' c := by
          simp only [delta, if_pos rfl, ← topUnitMap_comp, heπ, topUnitMap_id]
        have hDeltal (c : Aˣ) : topUnitMap (e l 0 hll) (delta l c) = 1 := by
          simp only [delta, if_neg hl, map_one]
        rw [hDelta0, hDelta0] at h0
        rw [hDeltal, hDeltal, mul_one, mul_one] at hlast
        have hEvalV (i : Fin (n + 2)) (h : x 0 ∈ (C i : Set X)) :
            ⊤ ≤ (e i 0 h ≫ q i) ⁻¹ᵁ V' := by
          intro z _
          change f' (q i (e i 0 h z)) ∉ B
          rw [hex]
          exact fun hh => hh.2 rfl
        have hmid := appLEUnitMap_hom_congr (heq 0 l 0 (hLoop 0).1 hll) V' ⊤
          (hEvalV 0 (hLoop 0).1) (hEvalV l hll) v'
        have hf : c 0 * t' a = c l * t' b :=
          h0.trans (congrArg (· * t' b) (hmid.trans hlast.symm))
        have eq := cycleUnit_eq c _ _ hpath hf
        apply Units.ext
        exact (ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso A).inv).mp
          inferInstance |>.1 (congrArg Units.val eq)
