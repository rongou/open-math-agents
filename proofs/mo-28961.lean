import OMAStatements.S_mo_28961

/-
Crux. For all schemes X and S and maps f : X ⟶ S and p : S ⟶ X with
p ≫ f = 𝟙 S and Function.Surjective f.appTop, for every X-module L equipped
with an isomorphism L ≅ SheafOfModules.unit X.ringCatSheaf and every
endomorphism d : L ⟶ L, if (Scheme.Modules.pullback p).map d = 𝟙 _, then d = 𝟙 _.
-/

open CategoryTheory AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open Opposite
open OMA.S_mo_28961

universe u

open Scheme.Modules

-- Evaluation along a section makes the map on global functions split.
private lemma appTop_surjective {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [UniversallyClosed f]
    (p : Spec (CommRingCat.of k) ⟶ X) (hp : p ≫ f = 𝟙 _) :
    Function.Surjective f.appTop := by
  have hcomp : f.appTop ≫ p.appTop = 𝟙 _ := by
    simpa [Scheme.Hom.comp_appTop] using congrArg (fun g : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k) => g.appTop) hp
  letI : Field Γ(X, ⊤) := (isField_of_universallyClosed k f).toField
  have hinj : Function.Injective p.appTop := p.appTop.hom.injective
  intro t
  refine ⟨p.appTop t, hinj ?_⟩
  change (f.appTop ≫ p.appTop) (p.appTop t) = p.appTop t
  simp [hcomp]

private lemma unit_hom_ext {S : Scheme.{u}} {M : S.Modules}
    (a b : SheafOfModules.unit S.ringCatSheaf ⟶ M)
    (h : a.val.app (op (⊤ : S.Opens)) (1 : Γ(S, ⊤)) = b.val.app (op (⊤ : S.Opens)) (1 : Γ(S, ⊤))) : a = b := by
  apply M.unitHomEquiv.injective
  apply Functor.sections_ext_iff.mpr
  intro U
  have ha := (M.unitHomEquiv a).property (homOfLE (le_top : U.unop ≤ ⊤)).op
  have hb := (M.unitHomEquiv b).property (homOfLE (le_top : U.unop ≤ ⊤)).op
  rw [← ha, ← hb]
  congr 1

private lemma opens_map_final {X S : Scheme.{u}} (f : X ⟶ S) :
    (TopologicalSpace.Opens.map f.base).Final := by
  let F := TopologicalSpace.Opens.map f.base
  let G := Functor.fromPUnit.{0} (⊤ : S.Opens)
  have : G.Final := Functor.final_fromPUnit_of_isTerminal Limits.isTerminalTop
  have : (G ⋙ F).Final :=
    Functor.final_fromPUnit_of_isTerminal (Limits.isTerminalTop (α := X.Opens))
  exact Functor.final_of_final_comp G F

private noncomputable def unitPullbackIso {X S : Scheme.{u}} (f : X ⟶ S) :
    (pullback f).obj (SheafOfModules.unit S.ringCatSheaf) ≅
      (SheafOfModules.unit X.ringCatSheaf : X.Modules) := by
  letI : (TopologicalSpace.Opens.map f.base).Final := opens_map_final f
  letI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (pullbackPushforwardAdjunction f).isRightAdjoint
  let e := SheafOfModules.pullbackObjUnitToUnit.{u, u, u, u, u} f.toRingCatSheafHom
  have he : IsIso e :=
    SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal
      (F := TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom
  exact @asIso (SheafOfModules X.ringCatSheaf) _ _ _ e he

private lemma pullback_unit_endo_surj {X S : Scheme.{u}} (f : X ⟶ S)
    (hf : Function.Surjective f.appTop) :
    Function.Surjective (fun a : End (SheafOfModules.unit S.ringCatSheaf : S.Modules) =>
      (pullback f).map a) := by
  let φ := f.toRingCatSheafHom
  letI : (SheafOfModules.pushforward φ).IsRightAdjoint :=
    (pullbackPushforwardAdjunction f).isRightAdjoint
  let v := unitPullbackIso f
  let j := SheafOfModules.unitToPushforwardObjUnit.{u, u, u, u, u} φ
  let A := pullbackPushforwardAdjunction f
  have he' : A.homEquiv _ _ v.hom = j :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit.{u, u, u, u, u} φ
  intro d
  let b := A.homEquiv _ _ (d ≫ v.hom)
  obtain ⟨t, ht⟩ := hf (b.val.app (op (⊤ : S.Opens)) (1 : Γ(S, ⊤)))
  let m : (SheafOfModules.unit S.ringCatSheaf).sections :=
    ⟨fun U => S.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op t, by
      intro U V g
      change S.presheaf.map g (S.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op t) = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl⟩
  let a : End (SheafOfModules.unit S.ringCatSheaf : S.Modules) :=
    (SheafOfModules.unit S.ringCatSheaf).unitHomEquiv.symm m
  refine ⟨a, ?_⟩
  suffices hm : (pullback f).map a ≫ v.hom = d ≫ v.hom by
    have hc (g : (pullback f).obj (SheafOfModules.unit S.ringCatSheaf) ⟶
        (pullback f).obj (SheafOfModules.unit S.ringCatSheaf)) :
        (g ≫ v.hom) ≫ v.inv = g :=
      (Category.assoc g v.hom v.inv).trans
        ((congrArg (g ≫ ·) v.hom_inv_id).trans (Category.comp_id g))
    exact (hc ((pullback f).map a)).symm.trans ((congrArg (· ≫ v.inv) hm).trans (hc d))
  apply (A.homEquiv _ _).injective
  change A.homEquiv _ _ ((pullback f).map a ≫ v.hom) = b
  refine (A.homEquiv_naturality_left a v.hom).trans ((congrArg (a ≫ ·) he').trans ?_)
  apply unit_hom_ext (a ≫ j) b
  have ha : (a.val.app (op (⊤ : S.Opens)) (1 : Γ(S, ⊤))) = t := by
    have hh := congrArg (fun s => s.val (op (⊤ : S.Opens)))
      ((SheafOfModules.unit S.ringCatSheaf).unitHomEquiv.apply_symm_apply m)
    exact hh.trans (by
      change S.presheaf.map (homOfLE (le_top : (⊤ : S.Opens) ≤ ⊤)).op t = t
      simp)
  change f.appTop ((a.val.app (op (⊤ : S.Opens)) (1 : Γ(S, ⊤)))) = b.val.app (op (⊤ : S.Opens)) (1 : Γ(S, ⊤))
  rw [ha, ht]

private lemma pullback_detects_unit_endo {X S : Scheme.{u}} (f : X ⟶ S) (p : S ⟶ X)
    (hp : p ≫ f = 𝟙 S) (hf : Function.Surjective f.appTop)
    {L : X.Modules} (e : L ≅ SheafOfModules.unit X.ringCatSheaf)
    (d : L ⟶ L) (hd : (pullback p).map d = 𝟙 _) : d = 𝟙 _ := by
  let w := e ≪≫ (unitPullbackIso f).symm
  obtain ⟨a, ha⟩ := pullback_unit_endo_surj f hf (w.inv ≫ d ≫ w.hom)
  change (pullback f).map a = _ at ha
  have hh : (pullback f ⋙ pullback p).map a = 𝟙 _ := by
    change (pullback p).map ((pullback f).map a) =
      𝟙 ((pullback p).obj ((pullback f).obj (SheafOfModules.unit S.ringCatSheaf)))
    rw [ha, Functor.map_comp, Functor.map_comp, hd, Category.id_comp, ← Functor.map_comp,
      w.inv_hom_id]
    exact (pullback p).map_id _
  let E := pullbackComp p f ≪≫ pullbackCongr hp ≪≫ pullbackId S
  have hE := E.hom.naturality a
  rw [hh, Category.id_comp] at hE
  have h₁ : a = 𝟙 _ := by
    apply (cancel_epi (E.hom.app _)).mp
    exact hE.symm.trans (Category.comp_id _).symm
  rw [h₁] at ha
  have hm := ((pullback f).map_id (SheafOfModules.unit S.ringCatSheaf : S.Modules)).symm.trans ha
  have h₂ := congrArg (fun z => w.hom ≫ z ≫ w.inv) hm
  simpa only [Category.assoc, Category.id_comp, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
    Category.comp_id, Iso.inv_hom_id] using h₂.symm

private lemma pullbackComp_left_congr {T X Z : Scheme.{u}} {a b : T ⟶ X}
    (h : a = b) (s : X ⟶ Z) (P : Z.Modules) :
    (pullbackCongr h).hom.app ((pullback s).obj P) ≫ (pullbackComp b s).hom.app P =
      (pullbackComp a s).hom.app P ≫ (pullbackCongr (congrArg (· ≫ s) h)).hom.app P := by
  subst b
  simp [pullbackCongr]

private lemma pullbackComp_right_congr {T X Z : Scheme.{u}} (p : T ⟶ X) {a b : X ⟶ Z}
    (h : a = b) (P : Z.Modules) :
    (pullback p).map ((pullbackCongr h).hom.app P) ≫ (pullbackComp p b).hom.app P =
      (pullbackComp p a).hom.app P ≫ (pullbackCongr (congrArg (p ≫ ·) h)).hom.app P := by
  subst b
  simp [pullbackCongr]

private lemma pullbackCongr_trans {T Z : Scheme.{u}} {a b c : T ⟶ Z}
    (h : a = b) (h' : b = c) (P : Z.Modules) :
    (pullbackCongr h).hom.app P ≫ (pullbackCongr h').hom.app P =
      (pullbackCongr (h.trans h')).hom.app P := by
  subst b
  subst c
  simp [pullbackCongr]

private lemma pullbackComp_assoc_app {T X Y Z : Scheme.{u}}
    (p : T ⟶ X) (s : X ⟶ Y) (i : Y ⟶ Z) (P : Z.Modules) :
    (pullback p).map ((pullbackComp s i).inv.app P) ≫
      (pullbackComp p s).hom.app ((pullback i).obj P) ≫
      (pullbackComp (p ≫ s) i).hom.app P =
      (pullbackComp p (s ≫ i)).hom.app P ≫
        (pullbackCongr (Category.assoc p s i).symm).hom.app P := by
  have h := NatTrans.congr_app (pseudofunctor_associativity p s i) P
  change (pullbackComp p (s ≫ i)).inv.app P ≫
    ((pullback p).map ((pullbackComp s i).inv.app P) ≫
      (pullbackComp p s).hom.app ((pullback i).obj P) ≫
      (pullbackComp (p ≫ s) i).hom.app P) =
    (pullbackCongr (Category.assoc p s i).symm).hom.app P at h
  rw [← h]
  simp

private lemma pullbackComp_assoc_forward {T X Y Z : Scheme.{u}}
    (p : T ⟶ X) (s : X ⟶ Y) (i : Y ⟶ Z) (P : Z.Modules) :
    (pullback p).map ((pullbackComp s i).hom.app P) ≫ (pullbackComp p (s ≫ i)).hom.app P =
      (pullbackComp p s).hom.app ((pullback i).obj P) ≫
        (pullbackComp (p ≫ s) i).hom.app P ≫
          (pullbackCongr (Category.assoc p s i)).hom.app P := by
  have h := congrArg (fun m => (pullback p).map ((pullbackComp s i).hom.app P) ≫ m)
    (pullbackComp_assoc_app p s i P)
  simp only [← (pullback p).map_comp_assoc, Iso.hom_inv_id_app,
    (pullback p).map_id, Category.id_comp] at h
  have h' := congrArg (· ≫ (pullbackCongr (Category.assoc p s i)).hom.app P) h
  have hc : (pullbackCongr (Category.assoc p s i).symm).hom.app P ≫
      (pullbackCongr (Category.assoc p s i)).hom.app P = 𝟙 _ := by
    rw [pullbackCongr_trans]
    simp [pullbackCongr]
  simpa only [Category.assoc, hc, Category.comp_id] using h'.symm

-- Pull back the symmetry along the equivariant map.
private noncomputable def restrictedSymmetry {X Z : Scheme.{u}} {s : X ⟶ Z}
    {i : Z ⟶ Z} {g : X ⟶ X} (H : s ≫ i = g ≫ s)
    {P : Z.Modules} (rho : P ≅ (pullback i).obj P) :
    (pullback s).obj P ≅ (pullback g).obj ((pullback s).obj P) :=
  (pullback s).mapIso rho ≪≫ (pullbackComp s i).app P ≪≫
    (pullbackCongr H).app P ≪≫ (pullbackComp g s).symm.app P

private lemma restrict_fiber {T X Z : Scheme.{u}} {s : X ⟶ Z}
    {i : Z ⟶ Z} {g : X ⟶ X} (H : s ≫ i = g ≫ s)
    {P : Z.Modules} (rho : P ≅ (pullback i).obj P) (p : T ⟶ X) (hp : p ≫ g = p) :
    let h : (p ≫ s) ≫ i = p ≫ s :=
      (Category.assoc p s i).trans ((congrArg (p ≫ ·) H).trans
        ((Category.assoc p g s).symm.trans (congrArg (· ≫ s) hp)))
    fiberAction (restrictedSymmetry H rho) p hp ≫ (pullbackComp p s).hom.app P =
      (pullbackComp p s).hom.app P ≫ fiberAction rho (p ≫ s) h := by
  dsimp only [fiberAction, restrictedSymmetry, Iso.trans_hom, Iso.symm_hom, Iso.app_hom,
    Iso.app_inv, Functor.mapIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [pullbackComp_left_congr hp s P]
  rw [reassoc_of% pullbackComp_assoc_app p g s P]
  rw [reassoc_of% pullbackComp_right_congr p H P]
  rw [reassoc_of% pullbackComp_assoc_forward p s i P]
  have hn := (pullbackComp p s).hom.naturality rho.hom
  change (pullback p).map ((pullback s).map rho.hom) ≫ _ = _ at hn
  rw [reassoc_of% hn]
  simp only [reassoc_of% pullbackCongr_trans, pullbackCongr_trans]

private lemma identity_symmetry_fiber {T S : Scheme.{u}} (p : T ⟶ S) (U : S.Modules) :
    fiberAction ((pullbackId S).symm.app U) p (Category.comp_id p) = 𝟙 _ := by
  have h := NatTrans.congr_app (pseudofunctor_left_unitality p) U
  change (pullbackComp p (𝟙 S)).inv.app U ≫
    (pullback p).map ((pullbackId S).hom.app U) =
      (pullbackCongr (Category.comp_id p)).hom.app U at h
  change (pullback p).map ((pullbackId S).inv.app U) ≫
    (pullbackComp p (𝟙 S)).hom.app U ≫ (pullbackCongr (Category.comp_id p)).hom.app U = _
  rw [← h]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← (pullback p).map_comp,
    Iso.inv_hom_id_app, (pullback p).map_id]

private lemma fiber_transport {T X : Scheme.{u}} {g : X ⟶ X}
    {L M : X.Modules} (w : L ≅ M) (r : M ≅ (pullback g).obj M)
    (p : T ⟶ X) (hp : p ≫ g = p) (h : fiberAction r p hp = 𝟙 _) :
    fiberAction (w ≪≫ r ≪≫ (pullback g).mapIso w.symm) p hp = 𝟙 _ := by
  unfold fiberAction at h ⊢
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
  have hc : (pullback p).map ((pullback g).map w.inv) ≫ (pullbackComp p g).hom.app L =
      (pullbackComp p g).hom.app M ≫ (pullback (p ≫ g)).map w.inv :=
    (pullbackComp p g).hom.naturality w.inv
  rw [reassoc_of% hc, (pullbackCongr hp).hom.naturality w.inv]
  have he := (reassoc_of% h) ((pullback p).map w.inv)
  rw [he]
  rw [← (pullback p).map_comp, w.hom_inv_id]
  exact (pullback p).map_id _

-- The trivial bundle inherits a symmetry from the identity over the base.
private lemma reference_symmetry {X S : Scheme.{u}} (f : X ⟶ S) (g : X ⟶ X)
    (hg : g ≫ f = f) {L : X.Modules}
    (w : L ≅ (pullback f).obj (SheafOfModules.unit S.ringCatSheaf)) :
    ∃ r : L ≅ (pullback g).obj L, ∀ {T : Scheme.{u}} (p : T ⟶ X) (hp : p ≫ g = p),
      fiberAction r p hp = 𝟙 _ := by
  let U : S.Modules := SheafOfModules.unit S.ringCatSheaf
  let q := (pullbackId S).symm.app U
  have H : f ≫ 𝟙 S = g ≫ f := (Category.comp_id f).trans hg.symm
  let r := restrictedSymmetry H q
  refine ⟨w ≪≫ r ≪≫ (pullback g).mapIso w.symm, ?_⟩
  intro T p hp
  apply fiber_transport
  apply (cancel_mono ((pullbackComp p f).hom.app U)).mp
  have h := restrict_fiber H q p hp
  dsimp only at h
  have hq := identity_symmetry_fiber (p ≫ f) U
  change fiberAction q (p ≫ f) (Category.comp_id _) = _ at hq
  rw [hq, Category.comp_id] at h
  rw [Category.id_comp]
  exact h

private lemma fiber_identity_unique {T X : Scheme.{u}} {g : X ⟶ X} {L : X.Modules}
    (r q : L ≅ (pullback g).obj L) (p : T ⟶ X) (hp : p ≫ g = p)
    (detect : ∀ d : L ⟶ L, (pullback p).map d = 𝟙 _ → d = 𝟙 _)
    (hr : fiberAction r p hp = 𝟙 _) (hq : fiberAction q p hp = 𝟙 _) :
    r = q := by
  have h := hr.trans hq.symm
  unfold fiberAction at h
  have hm := (cancel_mono
    ((pullbackComp p g).hom.app L ≫ (pullbackCongr hp).hom.app L)).mp h
  have hd : r.hom ≫ q.inv = 𝟙 _ := detect _ (by
    rw [(pullback p).map_comp, hm, ← (pullback p).map_comp, q.hom_inv_id]
    exact (pullback p).map_id _)
  apply Iso.ext
  simpa only [Category.assoc, q.inv_hom_id, Category.comp_id, Category.id_comp] using
    (congrArg (· ≫ q.hom) hd)

theorem OMA.solution : type_of% @OMA.S_mo_28961.main := by
  intro k _ _ _ X Y _ _ _ _ hX _ P hP rho h₀ x hx
  let s := secondZero X Y
  have hsection (y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
      y ≫ s = lift y η[Y] := by
    dsimp only [s, secondZero]
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hsym : s ≫ (ι[X] ⊗ₘ ι[Y]) = ι[X] ≫ s := by
    dsimp only [s, secondZero]
    apply CartesianMonoidalCategory.hom_ext <;> simp [GrpObj.one_inv]
  have H : s.left ≫ (ι[X] ⊗ₘ ι[Y]).left = ι[X].left ≫ s.left := by
    simpa only [Over.comp_left] using congrArg Over.Hom.left hsym
  have hp₀ : η[X].left ≫ ι[X].left = η[X].left := by
    simpa only [Over.comp_left] using congrArg Over.Hom.left (GrpObj.one_inv (G := X))
  have hxx : x ≫ ι[X] = x := by
    have h : x ^ 2 = 1 := by simpa only [hx] using pow_orderOf_eq_one x
    exact (eq_inv_of_mul_eq_one_right (by simpa only [pow_two] using h)).symm
  have hpx : x.left ≫ ι[X].left = x.left := by
    simpa only [Over.comp_left] using congrArg Over.Hom.left hxx
  have hbase : η[X].left ≫ X.hom = 𝟙 _ := Over.w η[X]
  letI : IsProper X.hom := hX.1
  letI : GeometricallyIntegral X.hom := hX.2.2
  letI : IsIntegral X.left := GeometricallyIntegral.isIntegral_of_subsingleton X.hom
  obtain ⟨e⟩ := hP.2.1
  let w := e ≪≫ (unitPullbackIso X.hom).symm
  obtain ⟨q, hq⟩ := reference_symmetry X.hom ι[X].left (Over.w ι[X]) w
  let r := restrictedSymmetry H rho
  have hzero : ActsAsIdentityOnFiber rho (η[X].left ≫ s.left) := by
    simpa only [← Over.comp_left, hsection] using h₀
  obtain ⟨_, hzero⟩ := hzero
  have hr : fiberAction r η[X].left hp₀ = 𝟙 _ := by
    apply (cancel_mono ((pullbackComp η[X].left s.left).hom.app P)).mp
    have hh := restrict_fiber H rho η[X].left hp₀
    dsimp only at hh
    simpa only [hzero, Category.comp_id, Category.id_comp] using hh
  have hrq : r = q := fiber_identity_unique r q η[X].left hp₀
    (pullback_detects_unit_endo X.hom η[X].left hbase
      (appTop_surjective X.hom η[X].left hbase) e) hr (hq η[X].left hp₀)
  have hfinal : ActsAsIdentityOnFiber rho (x.left ≫ s.left) := by
    have hh := restrict_fiber H rho x.left hpx
    dsimp only at hh
    change fiberAction r x.left hpx ≫ _ = _ at hh
    rw [hrq, hq, Category.id_comp] at hh
    have hfixed : (x.left ≫ s.left) ≫ (ι[X] ⊗ₘ ι[Y]).left = x.left ≫ s.left := by
      rw [Category.assoc, H, ← Category.assoc, hpx]
    refine ⟨hfixed, ?_⟩
    apply (cancel_epi ((pullbackComp x.left s.left).hom.app P)).mp
    rw [Category.comp_id]
    exact hh.symm
  simpa only [← Over.comp_left, hsection] using hfinal
