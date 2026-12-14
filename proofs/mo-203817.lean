import OMAStatements.S_mo_203817

namespace OMA.P_mo_203817

open OMA.S_mo_203817

/-! ### Part 1: Classical Set-Profunctors -/

private lemma nat_from {C D : SmallCat} {T : Profunctor C D} (R : LeftRepData T)
    (d : D.Obj) {c1 c2 : C.Obj} (v : C.Hom c1 c2) (f : C.Hom (R.repObj d) c1) :
    T.rmap v (R.fromHom d c1 f) = R.fromHom d c2 (C.comp v f) := by
  rw [← R.from_to d c2 (T.rmap v (R.fromHom d c1 f)), R.nat_to d v, R.to_from]

private def dualProfInv {C D : SmallCat} {T : Profunctor C D} (R : LeftRepData T)
    (d : D.Obj) (c : C.Obj) (f : C.Hom c (R.repObj d)) : (dualProfunctor T).val c d where
  app := fun x m => C.comp (R.toHom d x m) f
  nat := fun v m => by rw [R.nat_to d v m, C.comp_assoc]

private lemma dualProfInv_eval {C D : SmallCat} {T : Profunctor C D} (R : LeftRepData T)
    (d : D.Obj) (c : C.Obj) (eta : (dualProfunctor T).val c d) :
    dualProfInv R d c (dualProfEval R c d eta) = eta := by
  cases eta with
  | mk app nat =>
    dsimp only [dualProfInv, dualProfEval]
    congr 1
    funext x m
    rw [← nat (R.toHom d x m), nat_from R d, C.comp_id, R.from_to]

private lemma dualProfEval_inv {C D : SmallCat} {T : Profunctor C D} (R : LeftRepData T)
    (d : D.Obj) (c : C.Obj) (f : C.Hom c (R.repObj d)) :
    dualProfEval R c d (dualProfInv R d c f) = f := by
  dsimp only [dualProfEval, dualProfInv]
  rw [R.to_from, C.id_comp]

private def repMap {C D : SmallCat} {T : Profunctor C D} (R : LeftRepData T)
    {d1 d2 : D.Obj} (u : D.Hom d1 d2) : C.Hom (R.repObj d1) (R.repObj d2) :=
  R.toHom d1 (R.repObj d2) (T.lmap u (R.fromHom d2 (R.repObj d2) (C.id (R.repObj d2))))

private lemma toHom_lmap {C D : SmallCat} {T : Profunctor C D} (R : LeftRepData T)
    {d1 d2 : D.Obj} (u : D.Hom d1 d2) (c : C.Obj) (x : T.val d2 c) :
    R.toHom d1 c (T.lmap u x) = C.comp (R.toHom d2 c x) (repMap R u) := by
  have hx : x = T.rmap (R.toHom d2 c x) (R.fromHom d2 (R.repObj d2) (C.id (R.repObj d2))) := by
    rw [nat_from R d2, C.comp_id, R.from_to]
  calc R.toHom d1 c (T.lmap u x)
      = R.toHom d1 c (T.lmap u (T.rmap (R.toHom d2 c x) (R.fromHom d2 (R.repObj d2) (C.id (R.repObj d2))))) := by
          rw [← hx]
    _ = R.toHom d1 c (T.rmap (R.toHom d2 c x) (T.lmap u (R.fromHom d2 (R.repObj d2) (C.id (R.repObj d2))))) := by
          rw [T.comm]
    _ = C.comp (R.toHom d2 c x) (repMap R u) := R.nat_to d1 _ _

private def repFunctor {C D : SmallCat} {T : Profunctor C D} (R : LeftRepData T) :
    CatFunctor D C where
  obj := R.repObj
  map := fun u => repMap R u
  map_id := fun d => by
    dsimp only [repMap]
    rw [T.lmap_id, R.to_from]
  map_comp := fun g f => by
    dsimp only [repMap]
    rw [T.lmap_comp, toHom_lmap R f]; rfl

private lemma part1 :
    ∀ (C D : SmallCat) (T : Profunctor C D) (R : LeftRepData T),
      (∀ (d : D.Obj), ∃ (inv : ∀ c : C.Obj, C.Hom c (R.repObj d) → (dualProfunctor T).val c d),
        (∀ (c : C.Obj) (eta : (dualProfunctor T).val c d), inv c (dualProfEval R c d eta) = eta) ∧
        (∀ (c : C.Obj) (f : C.Hom c (R.repObj d)), dualProfEval R c d (inv c f) = f) ∧
        (∀ {c1 c2 : C.Obj} (v : C.Hom c1 c2) (eta : (dualProfunctor T).val c2 d),
          dualProfEval R c1 d ((dualProfunctor T).lmap v eta) = C.comp (dualProfEval R c2 d eta) v)) ∧
      (∃ (G : CatFunctor D C) (hobj : ∀ d : D.Obj, G.obj d = R.repObj d),
        ∀ {d1 d2 : D.Obj} (u : D.Hom d1 d2) (c : C.Obj) (x : T.val d2 c),
          R.toHom d1 c (T.lmap u x) =
          C.comp (R.toHom d2 c x) (hobj d2 ▸ hobj d1 ▸ G.map u)) := by
  intro C D T R
  refine ⟨?_, ?_⟩
  · intro d
    exact ⟨dualProfInv R d, dualProfInv_eval R d, dualProfEval_inv R d, fun _ _ => rfl⟩
  · refine ⟨repFunctor R, fun _ => rfl, ?_⟩
    intro d1 d2 u c x
    exact toHom_lmap R u c x

/-! ### Part 2: Enriched Ch(Z) Case -/

private lemma abHom_zero {G H : AbGroup} (f : AbHom G H) : f.toFun G.zero = H.zero := by
  have h1 := f.map_add G.zero G.zero
  rw [G.zero_add] at h1
  have h2 := congrArg (H.add (H.neg (f.toFun G.zero))) h1
  rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at h2
  exact h2.symm

private lemma abHom_neg {G H : AbGroup} (f : AbHom G H) (x : G.Carrier) :
    f.toFun (G.neg x) = H.neg (f.toFun x) := by
  have h1 : H.add (f.toFun (G.neg x)) (f.toFun x) = H.zero := by
    rw [← f.map_add, G.add_left_neg, abHom_zero f]
  have h2 := congrArg (H.add (H.neg (f.toFun x))) h1
  rw [H.add_zero, H.add_comm, H.add_assoc, H.add_comm (f.toFun x), H.add_left_neg, H.add_zero] at h2
  exact h2

private lemma add_right_neg (G : AbGroup) (x : G.Carrier) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm, G.add_left_neg]

private lemma cast_add {A : ChainCplx} {a b : Int} (h : a = b)
    (u v : (A.deg a).Carrier) :
    h ▸ ((A.deg a).add u v) = (A.deg b).add (h ▸ u) (h ▸ v) := by
  cases h; rfl

private lemma cast_neg {A : ChainCplx} {a b : Int} (h : a = b) (u : (A.deg a).Carrier) :
    h ▸ ((A.deg a).neg u) = (A.deg b).neg (h ▸ u) := by
  cases h; rfl

private lemma cast_chainMap {A B : ChainCplx} (phi : ChainMap A B) {a b : Int} (h : a = b)
    (u : (A.deg a).Carrier) :
    (phi.f b).toFun (h ▸ u) = h ▸ ((phi.f a).toFun u) := by
  cases h; rfl

private lemma cast_leftAct {C : LinearCat} (M : LeftChMod C) {X Y : C.Obj}
    (f : (C.Hom X Y).Carrier) {a b : Int} (h : a = b) (u : ((M.obj X).deg a).Carrier) :
    (M.act f b).toFun (h ▸ u) = h ▸ ((M.act f a).toFun u) := by
  cases h; rfl

/-- Right C-module dual of any left C-module M in Ch(Z). -/
private def dualRightOfLeft {C : LinearCat} (M : LeftChMod C) : RightChMod C where
  obj := fun c => dualCplx M c
  act := fun {c1 c2} f k => {
    toFun := fun eta => {
      app := fun X => {
        toFun := fun m => C.comp ((eta.app X).toFun m) f
        map_add := fun m1 m2 => by rw [(eta.app X).map_add, C.comp_add_left]
      }
      nat := fun g m => by dsimp only; rw [eta.nat g m, C.comp_assoc]
    }
    map_add := fun e1 e2 => by
      dsimp only [dualCplx, dualElemAb]; congr 1; funext X; congr 1; funext m; exact C.comp_add_left _ _ f
  }
  act_d := fun _ _ _ => rfl
  act_id := fun c k eta => by
    cases eta; dsimp only [dualCplx, dualElemAb]; congr 1; funext X; congr 1; funext m; exact C.comp_id _
  act_comp := fun g f k eta => by
    cases eta; dsimp only [dualCplx, dualElemAb]; congr 1; funext X; congr 1; funext m; exact (C.comp_assoc _ _ _).symm
  act_add := fun f1 f2 k eta => by
    cases eta; dsimp only [dualCplx, dualElemAb]; congr 1; funext X; congr 1; funext m; exact C.comp_add_right _ f1 f2

/-- Contravariant action of dualRightOfLeft on LeftChModHom. -/
private def dualRightMap {C : LinearCat} {M N : LeftChMod C} (phi : LeftChModHom M N) :
    RightChModHom (dualRightOfLeft N) (dualRightOfLeft M) where
  app := fun c => {
    f := fun k => {
      toFun := fun eta => {
        app := fun X => {
          toFun := fun m => (eta.app X).toFun (((phi.app X).f (-k)).toFun m)
          map_add := fun m1 m2 => by rw [((phi.app X).f (-k)).map_add, (eta.app X).map_add]
        }
        nat := fun {X Y} f m => by
          dsimp only
          rw [phi.nat f (-k) m, eta.nat f]
      }
      map_add := fun _ _ => rfl
    }
    comm := fun k eta => by
      dsimp only [dualRightOfLeft, dualCplx, dualElemAb]
      congr 1; funext X; congr 1; funext m
      rw [cast_chainMap (phi.app X) (by omega : -(k + 1) + 1 = -k), (phi.app X).comm (-(k + 1)) m]
  }
  nat := fun _ _ _ => rfl

/-- Helper: homotopy identity in dualRightOfLeft from a left-module homotopy. -/
private lemma dual_htpy_eq {C : LinearCat} {M N : LeftChMod C}
    (phi : LeftChModHom M N) (psi : LeftChModHom N M)
    (hM : ∀ (X : C.Obj) (n : Int), AbHom ((M.obj X).deg (n + 1)) ((M.obj X).deg n))
    (htpyM : ∀ (X : C.Obj) (n : Int) (m : ((M.obj X).deg (n + 1)).Carrier),
      ((M.obj X).deg (n + 1)).add
        (((psi.app X).f (n + 1)).toFun (((phi.app X).f (n + 1)).toFun m))
        (((M.obj X).deg (n + 1)).neg m) =
      ((M.obj X).deg (n + 1)).add
        (((M.obj X).d n).toFun ((hM X n).toFun m))
        ((hM X (n + 1)).toFun (((M.obj X).d (n + 1)).toFun m)))
    (c X : C.Obj) (k : Int) (eta : DualElem M c (k + 1))
    (m : ((M.obj X).deg (-(k + 1))).Carrier) :
    (C.Hom c X).add
      ((eta.app X).toFun (((psi.app X).f (-(k + 1))).toFun (((phi.app X).f (-(k + 1))).toFun m)))
      ((C.Hom c X).neg ((eta.app X).toFun m)) =
    (C.Hom c X).add
      ((eta.app X).toFun ((hM X (-(k + 1))).toFun
        ((by omega : -k = -(k + 1) + 1) ▸ ((by omega : -(k + 1) + 1 = -k) ▸
          ((M.obj X).d (-(k + 1))).toFun m))))
      ((eta.app X).toFun ((by omega : -((k + 1) + 1) + 1 = -(k + 1)) ▸
        ((M.obj X).d (-((k + 1) + 1))).toFun ((hM X (-((k + 1) + 1))).toFun
          ((by omega : -(k + 1) = -((k + 1) + 1) + 1) ▸ m)))) := by
  rw [← abHom_neg (eta.app X), ← (eta.app X).map_add]
  have h1 : (by omega : -k = -(k + 1) + 1) ▸ ((by omega : -(k + 1) + 1 = -k) ▸
      ((M.obj X).d (-(k + 1))).toFun m) = ((M.obj X).d (-(k + 1))).toFun m := by
    have hgen : ∀ {a b : Int} (hab : a = b) (hba : b = a) (u : ((M.obj X).deg a).Carrier),
        hba ▸ (hab ▸ u) = u := by intro a b hab hba u; cases hab; rfl
    exact hgen (by omega) (by omega) _
  rw [h1]
  rw [(C.Hom c X).add_comm, ← (eta.app X).map_add]
  apply congrArg (eta.app X).toFun
  have hgen2 : ∀ {n p : Int} (hnp : n + 1 = p) (hpn : p = n + 1)
      (u : ((M.obj X).deg p).Carrier),
      ((M.obj X).deg p).add
        (((psi.app X).f p).toFun (((phi.app X).f p).toFun u))
        (((M.obj X).deg p).neg u) =
      ((M.obj X).deg p).add
        (hnp ▸ ((M.obj X).d n).toFun ((hM X n).toFun (hpn ▸ u)))
        ((hM X p).toFun (((M.obj X).d p).toFun u)) := by
    intro n p hnp hpn u
    cases hnp
    exact htpyM X n u
  exact hgen2 (by omega : -((k + 1) + 1) + 1 = -(k + 1)) (by omega : -(k + 1) = -((k + 1) + 1) + 1) m

/-- Dual of a homotopy equivalence of left C-modules is a homotopy equivalence of right C-modules. -/
private def dualRightHtpyEquiv {C : LinearCat} {M N : LeftChMod C}
    (e : LeftChModHtpyEquiv M N) :
    RightChModHtpyEquiv (dualRightOfLeft M) (dualRightOfLeft N) where
  toN := dualRightMap e.toM
  toM := dualRightMap e.toN
  hM := fun c k => {
    toFun := fun eta => {
      app := fun X => {
        toFun := fun m =>
          (eta.app X).toFun ((e.hM X (-(k + 1))).toFun ((by omega : -k = -(k + 1) + 1) ▸ m))
        map_add := fun m1 m2 => by
          rw [cast_add (by omega : -k = -(k + 1) + 1), (e.hM X (-(k + 1))).map_add, (eta.app X).map_add]
      }
      nat := fun {X Y} f m => by
        dsimp only
        rw [← cast_leftAct M f (by omega : -k = -(k + 1) + 1), e.hM_nat f (-(k + 1)), eta.nat f]
    }
    map_add := fun _ _ => rfl
  }
  hM_nat := fun _ _ _ => rfl
  htpyM := fun c k eta => by
    dsimp only [dualRightOfLeft, dualRightMap, dualCplx, dualElemAb]
    congr 1; funext X; congr 1; funext m
    exact dual_htpy_eq e.toN e.toM e.hM e.htpyM c X k eta m
  hN := fun c k => {
    toFun := fun eta => {
      app := fun X => {
        toFun := fun m =>
          (eta.app X).toFun ((e.hN X (-(k + 1))).toFun ((by omega : -k = -(k + 1) + 1) ▸ m))
        map_add := fun m1 m2 => by
          rw [cast_add (by omega : -k = -(k + 1) + 1), (e.hN X (-(k + 1))).map_add, (eta.app X).map_add]
      }
      nat := fun {X Y} f m => by
        dsimp only
        rw [← cast_leftAct N f (by omega : -k = -(k + 1) + 1), e.hN_nat f (-(k + 1)), eta.nat f]
    }
    map_add := fun _ _ => rfl
  }
  hN_nat := fun _ _ _ => rfl
  htpyN := fun c k eta => by
    dsimp only [dualRightOfLeft, dualRightMap, dualCplx, dualElemAb]
    congr 1; funext X; congr 1; funext m
    exact dual_htpy_eq e.toM e.toN e.hN e.htpyN c X k eta m

/-- Enriched Yoneda map dualRightOfLeft (repLeftChMod C gd) -> repRightChMod C gd. -/
private def yonedaTo {C : LinearCat} (gd : C.Obj) :
    RightChModHom (dualRightOfLeft (repLeftChMod C gd)) (repRightChMod C gd) where
  app := fun c => {
    f := fun k => {
      toFun := match k with
        | Int.ofNat 0 => fun eta => (eta.app gd).toFun (C.id gd)
        | Int.ofNat (_ + 1) => fun _ => ()
        | Int.negSucc _ => fun _ => ()
      map_add := match k with
        | Int.ofNat 0 => fun _ _ => rfl
        | Int.ofNat (_ + 1) => fun _ _ => rfl
        | Int.negSucc _ => fun _ _ => rfl
    }
    comm := fun k eta => by
      cases k with
      | ofNat j =>
        cases j with
        | zero => rfl
        | succ _ => rfl
      | negSucc j =>
        cases j with
        | zero =>
          change (C.Hom c gd).zero = (eta.app gd).toFun (((repLeftChMod C gd).obj gd).deg (-(Int.negSucc 0))).zero
          exact (abHom_zero (eta.app gd)).symm
        | succ _ => rfl
  }
  nat := fun {c1 c2} f k eta => by
    cases k with
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ _ => rfl
    | negSucc _ => rfl

/-- Enriched Yoneda inverse repRightChMod C gd -> dualRightOfLeft (repLeftChMod C gd). -/
private def yonedaFrom {C : LinearCat} (gd : C.Obj) :
    RightChModHom (repRightChMod C gd) (dualRightOfLeft (repLeftChMod C gd)) where
  app := fun c => {
    f := fun k => {
      toFun := match k with
        | Int.ofNat 0 => fun f => {
            app := fun X => {
              toFun := fun g => C.comp g f
              map_add := fun g1 g2 => C.comp_add_left g1 g2 f
            }
            nat := fun g m => by dsimp only [repLeftChMod]; exact C.comp_assoc g m f
          }
        | Int.ofNat (j + 1) => fun _ => (dualElemAb (repLeftChMod C gd) c (Int.ofNat (j + 1))).zero
        | Int.negSucc j => fun _ => (dualElemAb (repLeftChMod C gd) c (Int.negSucc j)).zero
      map_add := match k with
        | Int.ofNat 0 => fun f1 f2 => by
            dsimp only [dualRightOfLeft, dualCplx, dualElemAb, repRightChMod, deg0Cplx]
            congr 1; funext X; congr 1; funext g
            exact C.comp_add_right g f1 f2
        | Int.ofNat (j + 1) => fun _ _ => by
            dsimp only [dualRightOfLeft, dualCplx]
            exact ((dualElemAb (repLeftChMod C gd) c (Int.ofNat (j + 1))).zero_add _).symm
        | Int.negSucc j => fun _ _ => by
            dsimp only [dualRightOfLeft, dualCplx]
            exact ((dualElemAb (repLeftChMod C gd) c (Int.negSucc j)).zero_add _).symm
    }
    comm := fun k m => by
      dsimp only [dualRightOfLeft, dualCplx, dualElemAb, repRightChMod, deg0Cplx]
      cases k with
      | ofNat j =>
        cases j with
        | zero =>
          congr 1; funext X; congr 1; funext u
          change C.comp (C.Hom gd X).zero m = (C.Hom c X).zero
          have h1 := C.comp_add_left (C.Hom gd X).zero (C.Hom gd X).zero m
          rw [(C.Hom gd X).zero_add] at h1
          have h2 := congrArg ((C.Hom c X).add ((C.Hom c X).neg (C.comp (C.Hom gd X).zero m))) h1
          rw [(C.Hom c X).add_left_neg, ← (C.Hom c X).add_assoc, (C.Hom c X).add_left_neg,
              (C.Hom c X).zero_add] at h2
          exact h2.symm
        | succ j' => rfl
      | negSucc j =>
        cases j with
        | zero =>
          congr 1; funext X; congr 1; funext g
          change (C.Hom c X).zero = C.comp g (C.Hom c gd).zero
          have h1 := C.comp_add_right g (C.Hom c gd).zero (C.Hom c gd).zero
          rw [(C.Hom c gd).zero_add] at h1
          have h2 := congrArg ((C.Hom c X).add ((C.Hom c X).neg (C.comp g (C.Hom c gd).zero))) h1
          rw [(C.Hom c X).add_left_neg, ← (C.Hom c X).add_assoc, (C.Hom c X).add_left_neg,
              (C.Hom c X).zero_add] at h2
          exact h2
        | succ j' => rfl
  }
  nat := fun {c1 c2} f k m => by
    cases k with
    | ofNat j =>
      cases j with
      | zero =>
        dsimp only [dualRightOfLeft, dualCplx, repRightChMod, deg0Cplx]
        congr 1; funext X; congr 1; funext g
        exact (C.comp_assoc g m f).symm
      | succ j' =>
        dsimp only [dualRightOfLeft, dualCplx, dualElemAb]
        congr 1; funext X; congr 1; funext u
        have h1 := C.comp_add_left (C.Hom c2 X).zero (C.Hom c2 X).zero f
        rw [(C.Hom c2 X).zero_add] at h1
        have h2 := congrArg ((C.Hom c1 X).add ((C.Hom c1 X).neg (C.comp (C.Hom c2 X).zero f))) h1
        rw [(C.Hom c1 X).add_left_neg, ← (C.Hom c1 X).add_assoc, (C.Hom c1 X).add_left_neg,
            (C.Hom c1 X).zero_add] at h2
        exact h2
    | negSucc j =>
      dsimp only [dualRightOfLeft, dualCplx, dualElemAb]
      congr 1; funext X; congr 1; funext u
      have h1 := C.comp_add_left (C.Hom c2 X).zero (C.Hom c2 X).zero f
      rw [(C.Hom c2 X).zero_add] at h1
      have h2 := congrArg ((C.Hom c1 X).add ((C.Hom c1 X).neg (C.comp (C.Hom c2 X).zero f))) h1
      rw [(C.Hom c1 X).add_left_neg, ← (C.Hom c1 X).add_assoc, (C.Hom c1 X).add_left_neg,
          (C.Hom c1 X).zero_add] at h2
      exact h2

private lemma yoneda_left_inv {C : LinearCat} (gd c : C.Obj) (k : Int)
    (eta : ((dualRightOfLeft (repLeftChMod C gd)).obj c).deg k |>.Carrier) :
    (((yonedaFrom gd).app c).f k).toFun ((((yonedaTo gd).app c).f k).toFun eta) = eta := by
  cases k with
  | ofNat j =>
    cases j with
    | zero =>
      cases eta with
      | mk app nat =>
        dsimp only [yonedaFrom, yonedaTo]
        congr 1; funext X; congr 1; funext g
        let g' : (C.Hom gd X).Carrier := g
        have hnat := nat g' (C.id gd)
        change (app X).toFun (C.comp g' (C.id gd)) = C.comp g' ((app gd).toFun (C.id gd)) at hnat
        rw [C.comp_id] at hnat
        exact hnat.symm
    | succ j' =>
      cases eta with
      | mk app nat =>
        dsimp only [yonedaFrom, yonedaTo, dualElemAb]
        congr 1; funext X; congr 1; funext u
        have hu : u = (((repLeftChMod C gd).obj X).deg (-(Int.ofNat (j' + 1)))).zero := rfl
        rw [hu, abHom_zero (app X)]
  | negSucc j =>
    cases eta with
    | mk app nat =>
      dsimp only [yonedaFrom, yonedaTo, dualElemAb]
      congr 1; funext X; congr 1; funext u
      have hu : u = (((repLeftChMod C gd).obj X).deg (-(Int.negSucc j))).zero := rfl
      rw [hu, abHom_zero (app X)]

private lemma yoneda_right_inv {C : LinearCat} (gd c : C.Obj) (k : Int)
    (m : ((repRightChMod C gd).obj c).deg k |>.Carrier) :
    (((yonedaTo gd).app c).f k).toFun ((((yonedaFrom gd).app c).f k).toFun m) = m := by
  cases k with
  | ofNat j =>
    cases j with
    | zero => exact C.id_comp m
    | succ _ => rfl
  | negSucc _ => rfl

/-- Compose a RightChModHtpyEquiv with a strict isomorphism on the right. -/
private def composeRightHtpyIso {C : LinearCat} {A B R : RightChMod C}
    (e : RightChModHtpyEquiv A B)
    (toR : RightChModHom B R) (fromR : RightChModHom R B)
    (h_left : ∀ (c : C.Obj) (k : Int) (x : ((B.obj c).deg k).Carrier),
      ((fromR.app c).f k).toFun (((toR.app c).f k).toFun x) = x)
    (h_right : ∀ (c : C.Obj) (k : Int) (y : ((R.obj c).deg k).Carrier),
      ((toR.app c).f k).toFun (((fromR.app c).f k).toFun y) = y) :
    RightChModHtpyEquiv A R where
  toN := {
    app := fun c => {
      f := fun k => {
        toFun := fun x => ((toR.app c).f k).toFun (((e.toN.app c).f k).toFun x)
        map_add := fun x1 x2 => by rw [((e.toN.app c).f k).map_add, ((toR.app c).f k).map_add]
      }
      comm := fun k x => by rw [(toR.app c).comm, (e.toN.app c).comm]
    }
    nat := fun f k x => by dsimp only; rw [e.toN.nat, toR.nat]
  }
  toM := {
    app := fun c => {
      f := fun k => {
        toFun := fun y => ((e.toM.app c).f k).toFun (((fromR.app c).f k).toFun y)
        map_add := fun y1 y2 => by rw [((fromR.app c).f k).map_add, ((e.toM.app c).f k).map_add]
      }
      comm := fun k y => by rw [(e.toM.app c).comm, (fromR.app c).comm]
    }
    nat := fun f k y => by dsimp only; rw [fromR.nat, e.toM.nat]
  }
  hM := e.hM
  hM_nat := e.hM_nat
  htpyM := fun c n x => by
    dsimp only
    rw [h_left c (n + 1) (((e.toN.app c).f (n + 1)).toFun x)]
    exact e.htpyM c n x
  hN := fun c n => {
    toFun := fun y => ((toR.app c).f n).toFun ((e.hN c n).toFun (((fromR.app c).f (n + 1)).toFun y))
    map_add := fun y1 y2 => by
      rw [((fromR.app c).f (n + 1)).map_add, (e.hN c n).map_add, ((toR.app c).f n).map_add]
  }
  hN_nat := fun f n y => by
    dsimp only
    rw [fromR.nat, e.hN_nat, toR.nat]
  htpyN := fun c n y => by
    dsimp only
    have h1 := congrArg ((toR.app c).f (n + 1)).toFun (e.htpyN c n (((fromR.app c).f (n + 1)).toFun y))
    rw [((toR.app c).f (n + 1)).map_add, abHom_neg ((toR.app c).f (n + 1)),
        h_right c (n + 1) y, ((toR.app c).f (n + 1)).map_add,
        ← (toR.app c).comm n, (fromR.app c).comm (n + 1)] at h1
    exact h1

private lemma part2 :
    ∀ (C D : LinearCat) (T : ChBimod C D) (d : D.Obj) (gd : C.Obj),
      Nonempty (LeftChModHtpyEquiv (T.leftMod d) (repLeftChMod C gd)) →
      Nonempty (RightChModHtpyEquiv (dualRightMod T d) (repRightChMod C gd)) := by
  intro C D T d gd ⟨e⟩
  exact ⟨composeRightHtpyIso (dualRightHtpyEquiv e) (yonedaTo gd) (yonedaFrom gd)
    (yoneda_left_inv gd) (yoneda_right_inv gd)⟩

/-! ### Part 3: Non-Degenerate Positive and Negative Witnesses over Z -/

private abbrev zAb : AbGroup where
  Carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := fun a b c => by omega
  zero_add := fun a => by omega
  add_zero := fun a => by omega
  add_left_neg := fun a => by omega
  add_comm := fun a b => by omega

private abbrev zzAb : AbGroup where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  add_assoc := fun a b c => by apply Prod.ext <;> omega
  zero_add := fun a => by apply Prod.ext <;> omega
  add_zero := fun a => by apply Prod.ext <;> omega
  add_left_neg := fun a => by apply Prod.ext <;> omega
  add_comm := fun a b => by apply Prod.ext <;> omega

private abbrev z2Ab : AbGroup where
  Carrier := Bool
  zero := false
  add := fun a b => xor a b
  neg := fun a => a
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  add_left_neg := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl

private abbrev oneZCat : LinearCat where
  Obj := Unit
  Hom := fun _ _ => zAb
  id := fun _ => 1
  comp := fun g f => g * f
  id_comp := fun f => Int.one_mul f
  comp_id := fun f => Int.mul_one f
  comp_assoc := fun h g f => Int.mul_assoc h g f
  comp_add_left := fun g1 g2 f => Int.add_mul g1 g2 f
  comp_add_right := fun g f1 f2 => Int.mul_add g f1 f2

/-! #### Part 3a: Positive witness T = Z[0] + Cone(id_Z) -/

private def coneCplx : ChainCplx where
  deg := fun n => match n with
    | Int.ofNat 0 => zzAb
    | Int.ofNat 1 => zAb
    | _ => zeroAb
  d := fun n => {
    toFun := match n with
      | Int.ofNat 0 => fun p => p.2
      | Int.ofNat 1 => fun _ => ()
      | Int.ofNat (_ + 2) => fun _ => ()
      | Int.negSucc 0 => fun _ => (0, 0)
      | Int.negSucc (_ + 1) => fun _ => ()
    map_add := match n with
      | Int.ofNat 0 => fun _ _ => rfl
      | Int.ofNat 1 => fun _ _ => rfl
      | Int.ofNat (_ + 2) => fun _ _ => rfl
      | Int.negSucc 0 => fun _ _ => rfl
      | Int.negSucc (_ + 1) => fun _ _ => rfl
  }
  d_sq := fun n _ => by
    cases n with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ k1 =>
        cases k1 with
        | zero => rfl
        | succ _ => rfl
    | negSucc k =>
      cases k with
      | zero => rfl
      | succ k1 =>
        cases k1 with
        | zero => rfl
        | succ _ => rfl

private def coneLeftMod : LeftChMod oneZCat where
  obj := fun _ => coneCplx
  act := fun (r : Int) n => {
    toFun := match n with
      | Int.ofNat 0 => fun (p : Int × Int) => (r * p.1, r * p.2)
      | Int.ofNat 1 => fun (c : Int) => r * c
      | Int.ofNat (_ + 2) => fun _ => ()
      | Int.negSucc _ => fun _ => ()
    map_add := match n with
      | Int.ofNat 0 => fun (p q : Int × Int) => by
          dsimp only [coneCplx, zzAb]
          apply Prod.ext <;> exact Int.mul_add r _ _
      | Int.ofNat 1 => fun (c1 c2 : Int) => Int.mul_add r c1 c2
      | Int.ofNat (_ + 2) => fun _ _ => rfl
      | Int.negSucc _ => fun _ _ => rfl
  }
  act_d := fun (r : Int) n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ k1 =>
        cases k1 with
        | zero => rfl
        | succ _ => rfl
    | negSucc k =>
      cases k with
      | zero =>
        change (0, 0) = (r * 0, r * 0)
        simp [Int.mul_zero]
      | succ _ => rfl
  act_id := fun _ n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        cases m; change (1 * _, 1 * _) = (_, _); simp [Int.one_mul]
      | succ k1 =>
        cases k1 with
        | zero => exact Int.one_mul (m : Int)
        | succ _ => rfl
    | negSucc _ => rfl
  act_comp := fun (g f : Int) n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        cases m; change (g * f * _, g * f * _) = (g * (f * _), g * (f * _))
        apply Prod.ext <;> exact Int.mul_assoc g f _
      | succ k1 =>
        cases k1 with
        | zero => exact Int.mul_assoc g f (m : Int)
        | succ _ => rfl
    | negSucc _ => rfl
  act_add := fun (f1 f2 : Int) n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        cases m; change ((f1 + f2) * _, (f1 + f2) * _) = (f1 * _ + f2 * _, f1 * _ + f2 * _)
        apply Prod.ext <;> exact Int.add_mul f1 f2 _
      | succ k1 =>
        cases k1 with
        | zero => exact Int.add_mul f1 f2 (m : Int)
        | succ _ => rfl
    | negSucc _ => rfl

private def coneBimod : ChBimod oneZCat oneZCat where
  leftMod := fun _ => coneLeftMod
  lact := fun {D1 D2} (r : Int) => {
    app := fun _ => {
      f := fun n => coneLeftMod.act (X := ()) (Y := ()) r n
      comm := fun n m => coneLeftMod.act_d (X := ()) (Y := ()) r n m
    }
    nat := fun {X Y} (f : Int) n m => by
      cases X; cases Y; cases D1; cases D2
      dsimp only
      rw [← coneLeftMod.act_comp (X := ()) (Y := ()) (Z := ()) r f n m,
          ← coneLeftMod.act_comp (X := ()) (Y := ()) (Z := ()) f r n m]
      have hcomm : oneZCat.comp (X := ()) (Y := ()) (Z := ()) r f =
                   oneZCat.comp (X := ()) (Y := ()) (Z := ()) f r := Int.mul_comm r f
      rw [hcomm]
  }
  lact_id := fun d c n m => by cases d; cases c; exact coneLeftMod.act_id () n m
  lact_comp := fun {D1 D2 D3} (g f : Int) c n m => by
    cases D1; cases D2; cases D3; cases c
    dsimp only
    rw [← coneLeftMod.act_comp (X := ()) (Y := ()) (Z := ()) f g n m]
    change (coneLeftMod.act (X := ()) (Y := ()) (g * f) n).toFun m =
           (coneLeftMod.act (X := ()) (Y := ()) (f * g) n).toFun m
    rw [Int.mul_comm g f]
  lact_add := fun {D1 D2} (u1 u2 : Int) c n m => by
    cases D1; cases D2; cases c
    exact coneLeftMod.act_add (X := ()) (Y := ()) u1 u2 n m

private def coneHtpyEquiv : LeftChModHtpyEquiv (coneBimod.leftMod ()) (repLeftChMod oneZCat ()) where
  toN := {
    app := fun _ => {
      f := fun n => {
        toFun := match n with
          | Int.ofNat 0 => fun (p : Int × Int) => p.1
          | Int.ofNat 1 => fun _ => ()
          | Int.ofNat (_ + 2) => fun _ => ()
          | Int.negSucc _ => fun _ => ()
        map_add := match n with
          | Int.ofNat 0 => fun _ _ => rfl
          | Int.ofNat 1 => fun _ _ => rfl
          | Int.ofNat (_ + 2) => fun _ _ => rfl
          | Int.negSucc _ => fun _ _ => rfl
      }
      comm := fun n _ => by
        cases n with
        | ofNat k =>
          cases k with
          | zero => rfl
          | succ k1 =>
            cases k1 with
            | zero => rfl
            | succ _ => rfl
        | negSucc k =>
          cases k with
          | zero => rfl
          | succ _ => rfl
    }
    nat := fun (r : Int) n m => by
      cases n with
      | ofNat k =>
        cases k with
        | zero => rfl
        | succ k1 =>
          cases k1 with
          | zero => rfl
          | succ _ => rfl
      | negSucc _ => rfl
  }
  toM := {
    app := fun _ => {
      f := fun n => {
        toFun := match n with
          | Int.ofNat 0 => fun (a : Int) => (a, 0)
          | Int.ofNat 1 => fun _ => (0 : Int)
          | Int.ofNat (_ + 2) => fun _ => ()
          | Int.negSucc _ => fun _ => ()
        map_add := match n with
          | Int.ofNat 0 => fun _ _ => rfl
          | Int.ofNat 1 => fun _ _ => rfl
          | Int.ofNat (_ + 2) => fun _ _ => rfl
          | Int.negSucc _ => fun _ _ => rfl
      }
      comm := fun n _ => by
        cases n with
        | ofNat k =>
          cases k with
          | zero => rfl
          | succ k1 =>
            cases k1 with
            | zero => rfl
            | succ _ => rfl
        | negSucc k =>
          cases k with
          | zero => rfl
          | succ _ => rfl
    }
    nat := fun (r : Int) n m => by
      cases n with
      | ofNat k =>
        cases k with
        | zero =>
          let a : Int := m
          change (r * a, 0) = (r * a, r * 0)
          simp [Int.mul_zero]
        | succ k1 =>
          cases k1 with
          | zero =>
            change (0 : Int) = r * 0
            exact (Int.mul_zero r).symm
          | succ _ => rfl
      | negSucc _ => rfl
  }
  hM := fun _ n => {
    toFun := match n with
      | Int.ofNat 0 => fun (c : Int) => (0, -c)
      | Int.ofNat 1 => fun _ => (0 : Int)
      | Int.ofNat (_ + 2) => fun _ => ()
      | Int.negSucc 0 => fun _ => ()
      | Int.negSucc (_ + 1) => fun _ => ()
    map_add := match n with
      | Int.ofNat 0 => fun (c1 c2 : Int) => by
          change (0, -(c1 + c2)) = (0 + 0, (-c1) + (-c2))
          apply Prod.ext <;> omega
      | Int.ofNat 1 => fun _ _ => rfl
      | Int.ofNat (_ + 2) => fun _ _ => rfl
      | Int.negSucc 0 => fun _ _ => rfl
      | Int.negSucc (_ + 1) => fun _ _ => rfl
  }
  hM_nat := fun (r : Int) n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        let c : Int := m
        change (0, -(r * c)) = (r * 0, r * (-c))
        apply Prod.ext
        · exact (Int.mul_zero r).symm
        · exact (Int.mul_neg r c).symm
      | succ k1 =>
        cases k1 with
        | zero =>
          change (0 : Int) = r * 0
          exact (Int.mul_zero r).symm
        | succ _ => rfl
    | negSucc k =>
      cases k with
      | zero => rfl
      | succ _ => rfl
  htpyM := fun _ n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        let c : Int := m
        change (0 : Int) + (-c) = (-c) + 0
        omega
      | succ _ => rfl
    | negSucc k =>
      cases k with
      | zero =>
        let p : Int × Int := m
        change (p.1 + (-p.1), 0 + (-p.2)) = (0 + 0, 0 + (-p.2))
        apply Prod.ext <;> omega
      | succ _ => rfl
  hN := fun _ n => {
    toFun := match n with
      | Int.ofNat 0 => fun _ => (0 : Int)
      | Int.ofNat (_ + 1) => fun _ => ()
      | Int.negSucc _ => fun _ => ()
    map_add := match n with
      | Int.ofNat 0 => fun _ _ => rfl
      | Int.ofNat (_ + 1) => fun _ _ => rfl
      | Int.negSucc _ => fun _ _ => rfl
  }
  hN_nat := fun (r : Int) n _ => by
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        change (0 : Int) = r * 0
        exact (Int.mul_zero r).symm
      | succ _ => rfl
    | negSucc _ => rfl
  htpyN := fun _ n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ _ => rfl
    | negSucc k =>
      cases k with
      | zero =>
        let a : Int := m
        change a + (-a) = (0 : Int) + 0
        omega
      | succ _ => rfl

private lemma part3a :
    ∃ (C D : LinearCat) (T : ChBimod C D) (c0 : C.Obj) (d0 : D.Obj),
      Nonempty (LeftChModHtpyEquiv (T.leftMod d0) (repLeftChMod C c0)) ∧
      Nonempty (RightChModHtpyEquiv (dualRightMod T d0) (repRightChMod C c0)) ∧
      (∃ x : (((T.leftMod d0).obj c0).deg 1).Carrier,
        x ≠ (((T.leftMod d0).obj c0).deg 1).zero) := by
  refine ⟨oneZCat, oneZCat, coneBimod, (), (), ⟨coneHtpyEquiv⟩, ?_, ?_⟩
  · exact part2 oneZCat oneZCat coneBimod () () ⟨coneHtpyEquiv⟩
  · refine ⟨(1 : Int), ?_⟩
    intro h
    change (1 : Int) = 0 at h
    omega

/-! #### Part 3b: Negative witness T = Z[0] + (Z --*2--> Z --q--> Z/2Z) -/

private def mod2Bool (c : Int) : Bool := (c % 2 != 0)

private lemma mod2Bool_add (a b : Int) : mod2Bool (a + b) = xor (mod2Bool a) (mod2Bool b) := by
  dsimp only [mod2Bool]
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have hab : (a + b) % 2 = 0 := by omega
    rw [ha, hb, hab]; rfl
  · have hab : (a + b) % 2 = 1 := by omega
    rw [ha, hb, hab]; rfl
  · have hab : (a + b) % 2 = 1 := by omega
    rw [ha, hb, hab]; rfl
  · have hab : (a + b) % 2 = 0 := by omega
    rw [ha, hb, hab]; rfl

private lemma mod2Bool_mul (r c : Int) : mod2Bool (r * c) = (mod2Bool r && mod2Bool c) := by
  dsimp only [mod2Bool]
  have hr : r % 2 = 0 ∨ r % 2 = 1 := by omega
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  have hrm : (r * c) % 2 = ((r % 2) * (c % 2)) % 2 := Int.mul_emod r c 2
  rcases hr with hr | hr <;> rcases hc with hc | hc
  · rw [hrm, hr, hc]; rfl
  · rw [hrm, hr, hc]; rfl
  · rw [hrm, hr, hc]; rfl
  · rw [hrm, hr, hc]; rfl

private def torsCplx : ChainCplx where
  deg := fun n => match n with
    | Int.ofNat 0 => zzAb
    | Int.ofNat 1 => zAb
    | Int.ofNat 2 => z2Ab
    | _ => zeroAb
  d := fun n => {
    toFun := match n with
      | Int.ofNat 0 => fun (p : Int × Int) => 2 * p.2
      | Int.ofNat 1 => fun (c : Int) => mod2Bool c
      | Int.ofNat 2 => fun _ => ()
      | Int.ofNat (_ + 3) => fun _ => ()
      | Int.negSucc 0 => fun _ => (0, 0)
      | Int.negSucc (_ + 1) => fun _ => ()
    map_add := match n with
      | Int.ofNat 0 => fun (p q : Int × Int) => by
          change 2 * (p.2 + q.2) = 2 * p.2 + 2 * q.2
          omega
      | Int.ofNat 1 => fun (c1 c2 : Int) => mod2Bool_add c1 c2
      | Int.ofNat 2 => fun _ _ => rfl
      | Int.ofNat (_ + 3) => fun _ _ => rfl
      | Int.negSucc 0 => fun _ _ => rfl
      | Int.negSucc (_ + 1) => fun _ _ => rfl
  }
  d_sq := fun n x => by
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        let p : Int × Int := x
        change mod2Bool (2 * p.2) = false
        dsimp only [mod2Bool]
        have h : (2 * p.2) % 2 = 0 := by omega
        rw [h]; rfl
      | succ k1 =>
        cases k1 with
        | zero => rfl
        | succ k2 =>
          cases k2 with
          | zero => rfl
          | succ _ => rfl
    | negSucc k =>
      cases k with
      | zero => rfl
      | succ k1 =>
        cases k1 with
        | zero => rfl
        | succ _ => rfl

private def torsLeftMod : LeftChMod oneZCat where
  obj := fun _ => torsCplx
  act := fun (r : Int) n => {
    toFun := match n with
      | Int.ofNat 0 => fun (p : Int × Int) => (r * p.1, r * p.2)
      | Int.ofNat 1 => fun (c : Int) => r * c
      | Int.ofNat 2 => fun (b : Bool) => mod2Bool r && b
      | Int.ofNat (_ + 3) => fun _ => ()
      | Int.negSucc _ => fun _ => ()
    map_add := match n with
      | Int.ofNat 0 => fun (p q : Int × Int) => by
          dsimp only [torsCplx, zzAb]
          apply Prod.ext <;> exact Int.mul_add r _ _
      | Int.ofNat 1 => fun (c1 c2 : Int) => Int.mul_add r c1 c2
      | Int.ofNat 2 => fun (b1 b2 : Bool) => by
          dsimp only [torsCplx, z2Ab]
          cases mod2Bool r <;> cases b1 <;> cases b2 <;> rfl
      | Int.ofNat (_ + 3) => fun _ _ => rfl
      | Int.negSucc _ => fun _ _ => rfl
  }
  act_d := fun (r : Int) n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        let p : Int × Int := m
        change 2 * (r * p.2) = r * (2 * p.2)
        rw [← Int.mul_assoc, Int.mul_comm 2 r, Int.mul_assoc]
      | succ k1 =>
        cases k1 with
        | zero => exact mod2Bool_mul r (m : Int)
        | succ k2 =>
          cases k2 with
          | zero => rfl
          | succ _ => rfl
    | negSucc k =>
      cases k with
      | zero =>
        change (0, 0) = (r * 0, r * 0)
        simp [Int.mul_zero]
      | succ _ => rfl
  act_id := fun _ n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        cases m; change (1 * _, 1 * _) = (_, _); simp [Int.one_mul]
      | succ k1 =>
        cases k1 with
        | zero => exact Int.one_mul (m : Int)
        | succ k2 =>
          cases k2 with
          | zero =>
            let b : Bool := m
            change (mod2Bool 1 && b) = b
            cases b <;> rfl
          | succ _ => rfl
    | negSucc _ => rfl
  act_comp := fun (g f : Int) n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        cases m
        change (g * f * _, g * f * _) = (g * (f * _), g * (f * _))
        apply Prod.ext <;> exact Int.mul_assoc g f _
      | succ k1 =>
        cases k1 with
        | zero => exact Int.mul_assoc g f (m : Int)
        | succ k2 =>
          cases k2 with
          | zero =>
            let b : Bool := m
            change (mod2Bool (g * f) && b) = (mod2Bool g && (mod2Bool f && b))
            rw [mod2Bool_mul]
            cases mod2Bool g <;> cases mod2Bool f <;> cases b <;> rfl
          | succ _ => rfl
    | negSucc _ => rfl
  act_add := fun (a b : Int) n m => by
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        cases m
        change ((a + b) * _, (a + b) * _) = (a * _ + b * _, a * _ + b * _)
        apply Prod.ext <;> exact Int.add_mul a b _
      | succ k1 =>
        cases k1 with
        | zero => exact Int.add_mul a b (m : Int)
        | succ k2 =>
          cases k2 with
          | zero =>
            let u : Bool := m
            change (mod2Bool (a + b) && u) = xor (mod2Bool a && u) (mod2Bool b && u)
            rw [mod2Bool_add]
            cases mod2Bool a <;> cases mod2Bool b <;> cases u <;> rfl
          | succ _ => rfl
    | negSucc _ => rfl

private def torsBimod : ChBimod oneZCat oneZCat where
  leftMod := fun _ => torsLeftMod
  lact := fun {D1 D2} (r : Int) => {
    app := fun _ => {
      f := fun n => torsLeftMod.act (X := ()) (Y := ()) r n
      comm := fun n m => torsLeftMod.act_d (X := ()) (Y := ()) r n m
    }
    nat := fun {X Y} (f : Int) n m => by
      cases X; cases Y; cases D1; cases D2
      dsimp only
      rw [← torsLeftMod.act_comp (X := ()) (Y := ()) (Z := ()) r f n m,
          ← torsLeftMod.act_comp (X := ()) (Y := ()) (Z := ()) f r n m]
      have hcomm : oneZCat.comp (X := ()) (Y := ()) (Z := ()) r f =
                   oneZCat.comp (X := ()) (Y := ()) (Z := ()) f r := Int.mul_comm r f
      rw [hcomm]
  }
  lact_id := fun d c n m => by cases d; cases c; exact torsLeftMod.act_id () n m
  lact_comp := fun {D1 D2 D3} (g f : Int) c n m => by
    cases D1; cases D2; cases D3; cases c
    dsimp only
    rw [← torsLeftMod.act_comp (X := ()) (Y := ()) (Z := ()) f g n m]
    change (torsLeftMod.act (X := ()) (Y := ()) (g * f) n).toFun m =
           (torsLeftMod.act (X := ()) (Y := ()) (f * g) n).toFun m
    rw [Int.mul_comm g f]
  lact_add := fun {D1 D2} (u1 u2 : Int) c n m => by
    cases D1; cases D2; cases c
    exact torsLeftMod.act_add (X := ()) (Y := ()) u1 u2 n m

private def torsIota : ChainMap ((repLeftChMod oneZCat ()).obj ()) ((torsBimod.leftMod ()).obj ()) where
  f := fun n => {
    toFun := match n with
      | Int.ofNat 0 => fun (a : Int) => (a, 0)
      | Int.ofNat 1 => fun _ => (0 : Int)
      | Int.ofNat 2 => fun _ => false
      | Int.ofNat (_ + 3) => fun _ => ()
      | Int.negSucc _ => fun _ => ()
    map_add := match n with
      | Int.ofNat 0 => fun _ _ => rfl
      | Int.ofNat 1 => fun _ _ => rfl
      | Int.ofNat 2 => fun _ _ => rfl
      | Int.ofNat (_ + 3) => fun _ _ => rfl
      | Int.negSucc _ => fun _ _ => rfl
  }
  comm := fun n _ => by
    cases n with
    | ofNat k =>
      cases k with
      | zero => rfl
      | succ k1 =>
        cases k1 with
        | zero => rfl
        | succ k2 =>
          cases k2 with
          | zero => rfl
          | succ _ => rfl
    | negSucc k =>
      cases k with
      | zero => rfl
      | succ _ => rfl

private lemma torsIota_qiso : IsQuasiIso torsIota := by
  refine ⟨?_, ?_⟩
  · intro n x _ hcob
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        rcases hcob with ⟨y, hy⟩
        let x' : Int := x
        have hy' : ((0 : Int), (0 : Int)) = (x', (0 : Int)) := hy
        have hx : x' = 0 := (Prod.mk.inj hy').1.symm
        exact ⟨(), hx.symm⟩
      | succ k1 =>
        exact ⟨(((repLeftChMod oneZCat ()).obj ()).deg (Int.ofNat (k1 + 1) - 1)).zero, rfl⟩
    | negSucc k =>
      exact ⟨(((repLeftChMod oneZCat ()).obj ()).deg (Int.negSucc k - 1)).zero, rfl⟩
  · intro n y hcyc
    cases n with
    | ofNat k =>
      cases k with
      | zero =>
        let p : Int × Int := y
        change 2 * p.2 = 0 at hcyc
        have hb : p.2 = 0 := by omega
        refine ⟨p.1, rfl, (), ?_⟩
        have hgoal : ((0 : Int), (0 : Int)) = (p.1 + (-p.1), 0 + (-p.2)) := by
          apply Prod.ext <;> omega
        exact hgoal
      | succ k1 =>
        cases k1 with
        | zero =>
          let c : Int := y
          change mod2Bool c = false at hcyc
          dsimp only [mod2Bool] at hcyc
          have hmod : c % 2 = 0 := by
            have h01 : c % 2 = 0 ∨ c % 2 = 1 := by omega
            rcases h01 with h0 | h1
            · exact h0
            · rw [h1] at hcyc
              exact Bool.noConfusion hcyc
          refine ⟨(), rfl, ((0, -(c / 2)) : Int × Int), ?_⟩
          have hgoal : 2 * (-(c / 2)) = (0 : Int) + (-c) := by omega
          exact hgoal
        | succ k2 =>
          cases k2 with
          | zero =>
            change Bool at y
            refine ⟨(), rfl, ((if y then (1 : Int) else (0 : Int)) : Int), ?_⟩
            cases y <;> rfl
          | succ k3 =>
            exact ⟨(), rfl, (((torsBimod.leftMod ()).obj ()).deg (Int.ofNat (k3 + 3) - 1)).zero, rfl⟩
    | negSucc k =>
      cases k with
      | zero =>
        exact ⟨(), rfl, (((torsBimod.leftMod ()).obj ()).deg (Int.negSucc 0 - 1)).zero, rfl⟩
      | succ k1 =>
        exact ⟨(), rfl, (((torsBimod.leftMod ()).obj ()).deg (Int.negSucc (k1 + 1) - 1)).zero, rfl⟩

private def torsZ : (((dualRightMod torsBimod ()).obj ()).deg 0).Carrier where
  app := fun _ => {
    toFun := fun p => p.2
    map_add := fun _ _ => rfl
  }
  nat := fun _ _ => rfl

private def torsY : (((dualRightMod torsBimod ()).obj ()).deg (0 - 1)).Carrier where
  app := fun _ => {
    toFun := fun c => c
    map_add := fun _ _ => rfl
  }
  nat := fun _ _ => rfl

private lemma part3b :
    ∃ (C D : LinearCat) (T : ChBimod C D) (c0 : C.Obj) (d0 : D.Obj)
      (iota : ChainMap ((repLeftChMod C c0).obj c0) ((T.leftMod d0).obj c0)),
      IsQuasiIso iota ∧
      (∃ z : (((dualRightMod T d0).obj c0).deg 0).Carrier,
        IsCocycle ((dualRightMod T d0).obj c0) 0 z ∧
        ¬ IsCoboundary ((dualRightMod T d0).obj c0) 0 z ∧
        IsCoboundary ((dualRightMod T d0).obj c0) 0
          ((((dualRightMod T d0).obj c0).deg 0).add z z)) := by
  refine ⟨oneZCat, oneZCat, torsBimod, (), (), torsIota, torsIota_qiso, torsZ, ?_, ?_, ?_⟩
  · -- IsCocycle
    dsimp only [IsCocycle, dualRightMod, dualCplx, dualElemAb, torsZ]
    congr 1
  · -- Not IsCoboundary
    rintro ⟨y, hy⟩
    have hval := congrArg (fun eta : DualElem torsLeftMod () 0 => (eta.app ()).toFun (0, 1)) hy
    let g : Int → Int := (y.app ()).toFun
    have hadd : g ((1 : Int) + 1) = g 1 + g 1 := (y.app ()).map_add (1 : Int) (1 : Int)
    have h2 : g 2 = 1 := hval
    have h11 : ((1 : Int) + 1) = 2 := rfl
    rw [h11, h2] at hadd
    omega
  · -- 2*z IsCoboundary
    refine ⟨torsY, ?_⟩
    dsimp only [dualRightMod, dualCplx, dualElemAb, torsY, torsZ, torsBimod, torsLeftMod, torsCplx]
    congr 1; funext X; congr 1; funext p
    change 2 * p.2 = p.2 + p.2
    omega

theorem main_aux : type_of% @OMA.S_mo_203817.main :=
  ⟨part1, part2, part3a, part3b⟩

end OMA.P_mo_203817

theorem OMA.solution : type_of% @OMA.S_mo_203817.main :=
  OMA.P_mo_203817.main_aux
