import OMAStatements.S_mo_289389
import Mathlib

-- Problem: mo-289389
-- Upstream: https://mathoverflow.net/questions/289389
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H289389
open OMA.S_mo_289389

theorem contMap_ext {X Y : T1Space} (f g : T1ContMap X Y) (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have e : f = g := funext h
      subst e
      rfl

theorem natTrans_ext {C : PointedCat} {F G : ModuliFunctor C} (a b : NatTrans F G)
    (h : ∀ T ξ, a.app T ξ = b.app T ξ) : a = b := by
  cases a with
  | mk a ha =>
    cases b with
    | mk b hb =>
      have e : a = b := funext fun T => funext fun ξ => h T ξ
      subst e
      rfl

theorem good_fib (S : T1GSpace) (Y : T1Space) (π : T1ContMap S.toT1Space Y)
    (hg : IsGoodQuotient S Y π) (Z : T1Space) (f : T1ContMap S.toT1Space Z)
    (hf : IsGInvariantMap S f.toFun) (x₁ x₂ : S.carrier)
    (h : π.toFun x₁ = π.toFun x₂) : f.toFun x₁ = f.toFun x₂ := by
  apply Classical.byContradiction
  intro hne
  exact hg.2.2.2.2 (fun x => f.toFun x = f.toFun x₁) (fun x => f.toFun x = f.toFun x₂)
    (f.continuous _ (Z.closed_singleton _)) (fun g x hx => (hf g x).trans hx)
    (f.continuous _ (Z.closed_singleton _)) (fun g x hx => (hf g x).trans hx)
    (fun x hx => hne (hx.1.symm.trans hx.2)) x₁ x₂ rfl rfl h

theorem good_cat (S : T1GSpace) (Y : T1Space) (π : T1ContMap S.toT1Space Y)
    (hg : IsGoodQuotient S Y π) : IsCategoricalQuotient S Y π := by
  refine ⟨hg.1, ?_⟩
  intro Z f hf
  have hgf : ∀ x, f.toFun (Classical.choose (hg.2.1 (π.toFun x))) = f.toFun x := fun x =>
    good_fib S Y π hg Z f hf _ _ (Classical.choose_spec (hg.2.1 (π.toFun x)))
  refine ⟨⟨fun y => f.toFun (Classical.choose (hg.2.1 y)), ?_⟩, hgf, ?_⟩
  · intro W hW
    apply (hg.2.2.1 (fun y => W (f.toFun (Classical.choose (hg.2.1 y))))).2
    have e : (fun x => W (f.toFun (Classical.choose (hg.2.1 (π.toFun x))))) =
        (fun x => W (f.toFun x)) := funext fun x => by rw [hgf x]
    show S.IsClosed (fun x => W (f.toFun (Classical.choose (hg.2.1 (π.toFun x)))))
    rw [e]
    exact f.continuous W hW
  · intro g' hg'
    apply contMap_ext
    intro y
    obtain ⟨x, rfl⟩ := hg.2.1 y
    exact (hg' x).trans (hgf x).symm

theorem cl_closed (S : T1GSpace) (x : S.carrier) :
    S.IsClosed (fun z => InOrbitClosure S x z) := by
  have h := S.closed_sInter {Z : S.carrier → Prop // S.IsClosed Z ∧ ∀ g : S.G, Z (S.act g x)}
    (fun i => i.1) (fun i => i.2.1)
  have e : (fun z => InOrbitClosure S x z) =
      (fun z => ∀ i : {Z : S.carrier → Prop // S.IsClosed Z ∧ ∀ g : S.G, Z (S.act g x)}, i.1 z) :=
    funext fun z => propext ⟨fun hz i => hz i.1 i.2.1 i.2.2, fun hz Z hZ ho => hz ⟨Z, hZ, ho⟩⟩
  rw [e]
  exact h

theorem cl_inv (S : T1GSpace) (x : S.carrier) :
    IsGInvariantSet S (fun z => InOrbitClosure S x z) := by
  intro g z hz Z hZ ho
  exact hz (fun y => Z (S.act g y)) (S.act_continuous g Z hZ) (fun h => by
    show Z (S.act g (S.act h x))
    rw [← S.act_mul]
    exact ho _)

theorem cl_self (S : T1GSpace) (x : S.carrier) : InOrbitClosure S x x := by
  intro Z _ ho
  have h := ho S.gOne
  rw [S.act_one] at h
  exact h

theorem good_sequiv (S : T1GSpace) (Y : T1Space) (π : T1ContMap S.toT1Space Y)
    (hg : IsGoodQuotient S Y π) (x₁ x₂ : S.carrier) :
    π.toFun x₁ = π.toFun x₂ ↔ SEquiv S x₁ x₂ := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact hg.2.2.2.2 _ _ (cl_closed S x₁) (cl_inv S x₁) (cl_closed S x₂) (cl_inv S x₂)
      (fun z hz => hn ⟨z, hz.1, hz.2⟩) x₁ x₂ (cl_self S x₁) (cl_self S x₂) h
  · rintro ⟨z, h1, h2⟩
    have k : ∀ x, InOrbitClosure S x z → π.toFun z = π.toFun x := fun x hx =>
      hx (fun y => π.toFun y = π.toFun x) (π.continuous _ (Y.closed_singleton _))
        (fun g => hg.1 g x)
    exact (k x₁ h1).symm.trans (k x₂ h2)

theorem lift_ext {S : T1GSpace} {M : ModuliFunctor T1TopCat} (P : GITPresentation S M)
    {Z : T1Space} (f₁ f₂ : T1ContMap S.toT1Space Z) (h₁ : IsGInvariantMap S f₁.toFun)
    (h₂ : IsGInvariantMap S f₂.toFun) (e : f₁ = f₂) : P.liftMap f₁ h₁ = P.liftMap f₂ h₂ := by
  subst e
  rfl

theorem eval_inj {S : T1GSpace} {M : ModuliFunctor T1TopCat} (P : GITPresentation S M)
    {Z : T1Space} (A B : NatTrans M (repFunctor T1TopCat Z))
    (h : P.evalMap A = P.evalMap B) : A = B := by
  rw [← P.lift_eval A, ← P.lift_eval B]
  exact lift_ext P _ _ _ _ h

theorem good_corep (S : T1GSpace) (M : ModuliFunctor T1TopCat) (P : GITPresentation S M)
    (Y : T1Space) (π : T1ContMap S.toT1Space Y) (hg : IsGoodQuotient S Y π) :
    Corepresents M Y (P.liftMap π hg.1) := by
  intro (Z : T1Space) Ψ
  obtain ⟨g, hg1, hg2⟩ := (good_cat S Y π hg).2 Z (P.evalMap Ψ) (P.evalMap_inv Ψ)
  have key : ∀ g' : T1ContMap Y Z, (∀ x, g'.toFun (π.toFun x) = (P.evalMap Ψ).toFun x) →
      natComp (yonedaPost g') (P.liftMap π hg.1) = Ψ := by
    intro g' h'
    apply eval_inj P
    exact (P.eval_natComp g' (P.liftMap π hg.1)).trans
      ((congrArg (T1TopCat.comp g') (P.eval_lift π hg.1)).trans (contMap_ext _ _ h'))
  refine ⟨g, fun T ξ => ?_, fun g' h' => ?_⟩
  · rw [key g hg1]
  · apply hg2 g'
    intro x
    have e : natComp (yonedaPost g') (P.liftMap π hg.1) = Ψ := natTrans_ext _ _ h'
    have e2 := (P.eval_natComp g' (P.liftMap π hg.1)).symm.trans (congrArg P.evalMap e)
    have e3 := (congrArg (T1TopCat.comp g') (P.eval_lift π hg.1)).symm.trans e2
    exact congrArg (fun (f : T1ContMap S.toT1Space Z) => f.toFun x) e3

theorem coarse_iff_geom (S : T1GSpace) (M : ModuliFunctor T1TopCat) (P : GITPresentation S M)
    (Y : T1Space) (π : T1ContMap S.toT1Space Y) (hg : IsGoodQuotient S Y π) :
    IsCoarseModuliSpace M Y (P.liftMap π hg.1) ↔ IsGeometricQuotient S Y π := by
  have hpt : ∀ x, ((P.liftMap π hg.1).app ptSpace (P.pointOf x)).toFun () = π.toFun x :=
    fun x => P.lift_point π hg.1 x
  constructor
  · rintro ⟨_, hinj, _⟩
    refine ⟨hg, fun x₁ x₂ => ⟨fun h => ?_, fun ⟨g, hgx⟩ => ?_⟩⟩
    · apply (P.pointOf_eq_iff x₁ x₂).1
      apply hinj
      apply contMap_ext
      intro u
      cases u
      exact (hpt x₁).trans (h.trans (hpt x₂).symm)
    · rw [← hgx]
      exact (hg.1 g x₁).symm
  · rintro ⟨_, hgeo⟩
    refine ⟨good_corep S M P Y π hg, fun ξ₁ ξ₂ h => ?_, fun (y : T1ContMap ptSpace Y) => ?_⟩
    · obtain ⟨x₁, rfl⟩ := P.pointOf_surj ξ₁
      obtain ⟨x₂, rfl⟩ := P.pointOf_surj ξ₂
      apply (P.pointOf_eq_iff x₁ x₂).2
      apply (hgeo x₁ x₂).1
      exact (hpt x₁).symm.trans
        ((congrArg (fun (f : T1ContMap ptSpace Y) => f.toFun ()) h).trans (hpt x₂))
    · obtain ⟨x, hx⟩ := hg.2.1 (y.toFun ())
      refine ⟨P.pointOf x, contMap_ext _ _ fun u => ?_⟩
      cases u
      exact (hpt x).trans hx

theorem coarse_iff_seq (S : T1GSpace) (M : ModuliFunctor T1TopCat) (P : GITPresentation S M)
    (Y : T1Space) (π : T1ContMap S.toT1Space Y) (hg : IsGoodQuotient S Y π) :
    IsCoarseModuliSpace M Y (P.liftMap π hg.1) ↔
      ∀ x₁ x₂ : S.carrier, SEquiv S x₁ x₂ → SameOrbit S x₁ x₂ := by
  rw [coarse_iff_geom S M P Y π hg]
  constructor
  · rintro ⟨_, h⟩ x₁ x₂ hs
    exact (h x₁ x₂).1 ((good_sequiv S Y π hg x₁ x₂).2 hs)
  · intro H
    refine ⟨hg, fun x₁ x₂ => ⟨fun h => H _ _ ((good_sequiv S Y π hg x₁ x₂).1 h), ?_⟩⟩
    rintro ⟨g, hgx⟩
    rw [← hgx]
    exact (hg.1 g x₁).symm

theorem so_refl (S : T1GSpace) (x : S.carrier) : SameOrbit S x x := ⟨S.gOne, S.act_one x⟩

theorem so_symm (S : T1GSpace) (x y : S.carrier) (h : SameOrbit S x y) : SameOrbit S y x := by
  obtain ⟨g, hg⟩ := h
  refine ⟨S.gInv g, ?_⟩
  rw [← hg, ← S.act_mul, S.gInv_mul, S.act_one]

theorem so_trans (S : T1GSpace) (x y z : S.carrier) (h : SameOrbit S x y)
    (h' : SameOrbit S y z) : SameOrbit S x z := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨S.gMul k g, ?_⟩
  rw [S.act_mul, hg, hk]

def qlift (S : T1GSpace) {Z : T1Space} (f : T1ContMap S.toT1Space Z)
    (hf : IsGInvariantMap S f.toFun) : Quot (SameOrbit S) → Z.carrier :=
  Quot.lift f.toFun (by
    rintro a b ⟨g, rfl⟩
    exact (hf g a).symm)

def univF (S : T1GSpace) : (orbitModuliFunctor S).obj S.toT1Space :=
  ⟨fun x => Quot.mk _ x, fun _ hZ _ => hZ⟩

def pointOf (S : T1GSpace) (x : S.carrier) : (orbitModuliFunctor S).obj ptSpace :=
  ⟨fun _ => Quot.mk _ x, fun _ _ _ => trivial⟩

def tMap (T : T1Space) (t : T.carrier) : T1ContMap ptSpace T :=
  ⟨fun _ => t, fun _ _ => trivial⟩

def liftM (S : T1GSpace) {Z : T1Space} (f : T1ContMap S.toT1Space Z)
    (hf : IsGInvariantMap S f.toFun) :
    NatTrans (orbitModuliFunctor S) (repFunctor T1TopCat Z) where
  app := fun T ξ => ⟨fun t => qlift S f hf (ξ.1 t), by
    intro W hW
    have hinv : IsGInvariantSet S (fun x => W (f.toFun x)) := fun g x hx => by
      show W (f.toFun (S.act g x))
      rw [hf g x]
      exact hx
    have h := ξ.2 (fun x => W (f.toFun x)) (f.continuous W hW) hinv
    refine cast (congrArg T.IsClosed (funext fun t => ?_)) h
    generalize ξ.1 t = q
    induction q using Quot.ind
    rfl⟩
  naturality := fun _ _ => rfl

theorem liftM_app (S : T1GSpace) {Z : T1Space} (f : T1ContMap S.toT1Space Z)
    (hf : IsGInvariantMap S f.toFun) (T : T1Space) (ξ : (orbitModuliFunctor S).obj T)
    (t : T.carrier) : ((liftM S f hf).app T ξ).toFun t = qlift S f hf (ξ.1 t) := rfl

theorem qlift_mk (S : T1GSpace) {Z : T1Space} (f : T1ContMap S.toT1Space Z)
    (hf : IsGInvariantMap S f.toFun) (x : S.carrier) :
    qlift S f hf (Quot.mk _ x) = f.toFun x := rfl

theorem app_pt (S : T1GSpace) {Z : T1Space}
    (Ψ : NatTrans (orbitModuliFunctor S) (repFunctor T1TopCat Z)) (T : T1Space)
    (ξ : (orbitModuliFunctor S).obj T) (t : T.carrier) (x : S.carrier)
    (hx : ξ.1 t = Quot.mk _ x) :
    (Ψ.app T ξ).toFun t = (Ψ.app ptSpace (pointOf S x)).toFun () := by
  have h := Ψ.naturality (tMap T t) ξ
  have e : (orbitModuliFunctor S).map (tMap T t) ξ = pointOf S x :=
    Subtype.ext (funext fun _ => hx)
  exact (congrArg (fun (f : T1ContMap ptSpace Z) => f.toFun ())
    (h.symm.trans (congrArg (Ψ.app ptSpace) e)))

def genP (S : T1GSpace) : GITPresentation S (orbitModuliFunctor S) where
  univFamily := univF S
  evalMap := fun Ψ => Ψ.app S.toT1Space (univF S)
  evalMap_inv := fun Ψ g x => by
    rw [app_pt S Ψ S.toT1Space (univF S) (S.act g x) (S.act g x) rfl,
      app_pt S Ψ S.toT1Space (univF S) x x rfl]
    have e : pointOf S (S.act g x) = pointOf S x :=
      Subtype.ext (funext fun _ => (Quot.sound (so_symm S _ _ ⟨g, rfl⟩)))
    rw [e]
  liftMap := fun f hf => liftM S f hf
  eval_lift := fun f hf => contMap_ext _ _ fun _ => rfl
  lift_eval := fun Ψ => natTrans_ext _ _ fun T ξ => contMap_ext _ _ fun t => by
    obtain ⟨x, hx⟩ := Quot.exists_rep (ξ.1 t)
    rw [app_pt S Ψ T ξ t x hx.symm]
    refine (liftM_app S _ _ T ξ t).trans ?_
    rw [← hx]
    exact (qlift_mk S _ _ x).trans (app_pt S Ψ S.toT1Space (univF S) x x rfl)
  eval_natComp := fun _ _ => rfl
  pointOf := pointOf S
  pointOf_surj := fun ξ => by
    obtain ⟨x, hx⟩ := Quot.exists_rep (ξ.1 ())
    exact ⟨x, Subtype.ext (funext fun u => by cases u; exact hx)⟩
  pointOf_eq_iff := fun x₁ x₂ => by
    constructor
    · intro h
      have h1 := congrArg (fun ξ : (orbitModuliFunctor S).obj ptSpace => ξ.1 ()) h
      have h2 : Quot.lift (fun y => SameOrbit S x₁ y)
          (fun a b hab => propext ⟨fun ha => so_trans S _ _ _ ha hab,
            fun hb => so_trans S _ _ _ hb (so_symm S _ _ hab)⟩) (Quot.mk _ x₁) :=
        so_refl S x₁
      rw [show (Quot.mk (SameOrbit S) x₁) = Quot.mk _ x₂ from h1] at h2
      exact h2
    · intro h
      exact Subtype.ext (funext fun _ => Quot.sound h)
  lift_point := fun _ _ _ => rfl

theorem good_to_pt (S : T1GSpace) (x0 : S.carrier)
    (H : ∀ Z₁ Z₂ : S.carrier → Prop, S.IsClosed Z₁ → IsGInvariantSet S Z₁ →
      S.IsClosed Z₂ → IsGInvariantSet S Z₂ → ∀ x₁ x₂, Z₁ x₁ → Z₂ x₂ → ∃ x, Z₁ x ∧ Z₂ x) :
    IsGoodQuotient S ptSpace (toPtMap S.toT1Space) := by
  refine ⟨fun _ _ => rfl, fun _ => ⟨x0, rfl⟩,
    fun U => ⟨fun _ => (toPtMap S.toT1Space).continuous U trivial, fun _ => trivial⟩,
    fun _ _ _ => trivial, ?_⟩
  intro Z₁ Z₂ h1 i1 h2 i2 hd x₁ x₂ hx₁ hx₂ _
  obtain ⟨x, hx⟩ := H Z₁ Z₂ h1 i1 h2 i2 x₁ x₂ hx₁ hx₂
  exact hd x hx

theorem aff_none (Z : Option Int → Prop) (hZ : affineLineGSpace.IsClosed Z) (x : Option Int)
    (ho : ∀ g : Int, Z (affineLineGSpace.act g x)) : Z none := by
  cases x with
  | none => exact ho 0
  | some z =>
    rcases hZ with hall | ⟨N, hN⟩
    · exact hall none
    · have h1 : Z (some (((N : Int) - z) + z)) := ho ((N : Int) - z)
      rw [Int.sub_add_cancel] at h1
      have h2 := hN _ h1
      exact absurd h2 (Nat.lt_irrefl N)

theorem aff_good : IsGoodQuotient affineLineGSpace ptSpace (toPtMap affineLineGSpace.toT1Space) :=
  good_to_pt affineLineGSpace none fun Z₁ Z₂ h1 i1 h2 i2 x₁ x₂ hx₁ hx₂ =>
    ⟨none, aff_none Z₁ h1 x₁ (fun g => i1 g x₁ hx₁), aff_none Z₂ h2 x₂ (fun g => i2 g x₂ hx₂)⟩

theorem aff_not_geom :
    ¬ IsGeometricQuotient affineLineGSpace ptSpace (toPtMap affineLineGSpace.toT1Space) := by
  rintro ⟨_, h⟩
  obtain ⟨g, hg⟩ := (h none (some 0)).1 rfl
  have e : (none : Option Int) = some 0 := hg
  cases e

theorem st_geom :
    IsGeometricQuotient stableOrbitGSpace ptSpace (toPtMap stableOrbitGSpace.toT1Space) := by
  refine ⟨good_to_pt stableOrbitGSpace (0 : Int)
      fun Z₁ Z₂ _ i1 _ i2 (x₁ x₂ : Int) hx₁ hx₂ => ⟨(0 : Int), ?_, ?_⟩,
    fun (x₁ x₂ : Int) => ⟨fun _ => ⟨x₂ - x₁, ?_⟩, fun _ => rfl⟩⟩
  · have h : Z₁ (-x₁ + x₁) := i1 (-x₁) x₁ hx₁
    rw [Int.add_left_neg] at h
    exact h
  · have h : Z₂ (-x₂ + x₂) := i2 (-x₂) x₂ hx₂
    rw [Int.add_left_neg] at h
    exact h
  · show (x₂ - x₁) + x₁ = x₂
    exact Int.sub_add_cancel _ _

theorem aff_qsub (q₁ q₂ : Quot (SEquiv affineLineGSpace)) : q₁ = q₂ := by
  have hs : ∀ x, SEquiv affineLineGSpace x none := fun x =>
    ⟨none, fun Z hZ ho => aff_none Z hZ x ho, fun Z hZ ho => ho (0 : Int)⟩
  induction q₁ using Quot.ind with
  | mk x =>
    induction q₂ using Quot.ind with
    | mk y => exact (Quot.sound (hs x)).trans (Quot.sound (hs y)).symm

theorem aff_objsub (T : T1Space) (ξ ξ' : (sEquivModuliFunctor affineLineGSpace).obj T) :
    ξ = ξ' := Subtype.ext (funext fun _ => aff_qsub _ _)

def affPhi : NatTrans (sEquivModuliFunctor affineLineGSpace) (repFunctor T1TopCat ptSpace) where
  app := fun T _ => toPtMap T
  naturality := fun _ _ => rfl

def affXi0 : (sEquivModuliFunctor affineLineGSpace).obj ptSpace :=
  ⟨fun _ => Quot.mk _ none, fun _ _ => trivial⟩

theorem aff_coarse :
    IsCoarseModuliSpace (sEquivModuliFunctor affineLineGSpace) ptSpace affPhi := by
  refine ⟨fun Z Ψ => ⟨Ψ.app ptSpace affXi0, fun T ξ => ?_, fun g' H => ?_⟩,
    fun a b _ => aff_objsub _ a b,
    fun (y : T1ContMap ptSpace ptSpace) => ⟨affXi0, contMap_ext _ _ fun _ => rfl⟩⟩
  · exact ((congrArg (Ψ.app T) (aff_objsub T ξ _)).trans
      (Ψ.naturality (toPtMap T) affXi0)).symm
  · apply contMap_ext
    intro u
    cases u
    exact congrArg (fun (f : T1ContMap ptSpace Z) => f.toFun ()) (H ptSpace affXi0)

theorem corep_unique (C : PointedCat) (M : ModuliFunctor C) (Y₁ Y₂ : C.Obj)
    (Φ₁ : NatTrans M (repFunctor C Y₁)) (Φ₂ : NatTrans M (repFunctor C Y₂))
    (h1 : Corepresents M Y₁ Φ₁) (h2 : Corepresents M Y₂ Φ₂) : Nonempty (CatIso C Y₁ Y₂) := by
  obtain ⟨f, hf, _⟩ := h1 Y₂ Φ₂
  obtain ⟨g, hg, _⟩ := h2 Y₁ Φ₁
  obtain ⟨_, _, u1⟩ := h1 Y₁ Φ₁
  obtain ⟨_, _, u2⟩ := h2 Y₂ Φ₂
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · have a := u1 (C.comp g f) (fun T ξ => by
      show C.comp (C.comp g f) (Φ₁.app T ξ) = Φ₁.app T ξ
      exact (C.comp_assoc g f _).trans ((congrArg (C.comp g) (hf T ξ)).trans (hg T ξ)))
    have b := u1 (C.id Y₁) (fun T ξ => by
      show C.comp (C.id Y₁) (Φ₁.app T ξ) = Φ₁.app T ξ
      exact C.id_comp _)
    exact a.trans b.symm
  · have a := u2 (C.comp f g) (fun T ξ => by
      show C.comp (C.comp f g) (Φ₂.app T ξ) = Φ₂.app T ξ
      exact (C.comp_assoc f g _).trans ((congrArg (C.comp f) (hg T ξ)).trans (hf T ξ)))
    have b := u2 (C.id Y₂) (fun T ξ => by
      show C.comp (C.id Y₂) (Φ₂.app T ξ) = Φ₂.app T ξ
      exact C.id_comp _)
    exact a.trans b.symm

end OMA.H289389

open OMA.H289389 in
theorem OMA.solution : type_of% @OMA.S_mo_289389.main :=
  ⟨⟨good_cat, good_sequiv, good_corep⟩,
   fun S M P Y π hg => ⟨coarse_iff_geom S M P Y π hg, coarse_iff_seq S M P Y π hg⟩,
   ⟨aff_good, aff_not_geom, genP _, aff_good, good_corep _ _ (genP _) _ _ aff_good,
    fun hc => aff_not_geom ((coarse_iff_geom _ _ (genP _) _ _ aff_good).1 hc)⟩,
   ⟨⟨st_geom, _, (coarse_iff_geom _ _ (genP _) _ _ st_geom.1).2 st_geom⟩,
    ⟨affPhi, aff_coarse⟩, corep_unique⟩⟩
