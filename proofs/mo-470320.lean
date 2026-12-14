import OMAStatements.S_mo_470320

namespace OMA.P_mo_470320

open OMA.S_mo_470320

/-! ## General Categorical Helpers: Yoneda, Co-Yoneda, and Adjunction Naturality -/

private theorem natIso_inv_naturality {C D : Cat.{1}} {F G : Functor C D}
    (η : NatIso F G) {X Y : C.Obj} (f : C.Hom X Y) :
    D.comp (η.app Y).inv (G.map f) = D.comp (F.map f) (η.app X).inv := by
  have h1 := congrArg (fun u => D.comp (η.app Y).inv (D.comp u (η.app X).inv)) (η.naturality f)
  rw [D.assoc, ← D.assoc (η.app Y).inv, (η.app Y).inv_hom, D.id_comp] at h1
  rw [D.assoc, (η.app X).hom_inv, D.comp_id] at h1
  exact h1.symm

private theorem adj_nat_left_inv {C D : Cat.{1}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X1 X2 : C.Obj} {Y : D.Obj}
    (h : C.Hom X1 X2) (g : C.Hom X2 (R.obj Y)) :
    adj.homEquivInv X1 Y (C.comp g h) = D.comp (adj.homEquivInv X2 Y g) (L.map h) := by
  have h1 := adj.naturality_left h (adj.homEquivInv X2 Y g)
  rw [adj.right_inv] at h1
  have h2 := congrArg (adj.homEquivInv X1 Y) h1
  rw [adj.left_inv] at h2
  exact h2.symm

private theorem adj_nat_right_inv {C D : Cat.{1}} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y1 Y2 : D.Obj}
    (k : D.Hom Y1 Y2) (g : C.Hom X (R.obj Y1)) :
    adj.homEquivInv X Y2 (C.comp (R.map k) g) = D.comp k (adj.homEquivInv X Y1 g) := by
  have h1 := adj.naturality_right k (adj.homEquivInv X Y1 g)
  rw [adj.right_inv] at h1
  have h2 := congrArg (adj.homEquivInv X Y2) h1
  rw [adj.left_inv] at h2
  exact h2.symm

private def yonedaIso {C : Cat.{1}} {X Y : C.Obj}
    (toFun : ∀ B : C.Obj, C.Hom B X → C.Hom B Y)
    (invFun : ∀ B : C.Obj, C.Hom B Y → C.Hom B X)
    (left_inv : ∀ (B : C.Obj) (f : C.Hom B X), invFun B (toFun B f) = f)
    (right_inv : ∀ (B : C.Obj) (g : C.Hom B Y), toFun B (invFun B g) = g)
    (nat_to : ∀ {B1 B2 : C.Obj} (h : C.Hom B1 B2) (f : C.Hom B2 X),
      toFun B1 (C.comp f h) = C.comp (toFun B2 f) h)
    (nat_inv : ∀ {B1 B2 : C.Obj} (h : C.Hom B1 B2) (g : C.Hom B2 Y),
      invFun B1 (C.comp g h) = C.comp (invFun B2 g) h) :
    CatIso C X Y where
  hom := toFun X (C.id X)
  inv := invFun Y (C.id Y)
  hom_inv := by
    rw [← nat_to (invFun Y (C.id Y)) (C.id X), C.id_comp, right_inv]
  inv_hom := by
    rw [← nat_inv (toFun X (C.id X)) (C.id Y), C.id_comp, left_inv]

private def coYonedaIso {C : Cat.{1}} {X Y : C.Obj}
    (toFun : ∀ D : C.Obj, C.Hom X D → C.Hom Y D)
    (invFun : ∀ D : C.Obj, C.Hom Y D → C.Hom X D)
    (left_inv : ∀ (D : C.Obj) (f : C.Hom X D), invFun D (toFun D f) = f)
    (right_inv : ∀ (D : C.Obj) (g : C.Hom Y D), toFun D (invFun D g) = g)
    (nat_to : ∀ {D1 D2 : C.Obj} (k : C.Hom D1 D2) (f : C.Hom X D1),
      toFun D2 (C.comp k f) = C.comp k (toFun D1 f))
    (nat_inv : ∀ {D1 D2 : C.Obj} (k : C.Hom D1 D2) (g : C.Hom Y D1),
      invFun D2 (C.comp k g) = C.comp k (invFun D1 g)) :
    CatIso C X Y where
  hom := invFun Y (C.id Y)
  inv := toFun X (C.id X)
  hom_inv := by
    rw [← nat_to (invFun Y (C.id Y)) (C.id X), C.comp_id, right_inv]
  inv_hom := by
    rw [← nat_inv (toFun X (C.id X)) (C.id Y), C.comp_id, left_inv]

/-! ## Part 1: General Adjunction & Truncation Analysis -/

private def rightAdjointOnDiscreteIso (S : AdjunctionWithDiscrete) (A : S.CRing.Obj) :
    CatIso S.AnAlg (S.G.obj (S.iotaCn.obj A)) (S.iotaAn.obj A) :=
  let ptHom : ∀ B : S.AnAlg.Obj, S.CRing.Hom (S.pi0Cn.obj (S.theta.obj B)) (S.pi0An.obj B) :=
    fun B => (S.pi0_theta.app B).hom
  let ptInv : ∀ B : S.AnAlg.Obj, S.CRing.Hom (S.pi0An.obj B) (S.pi0Cn.obj (S.theta.obj B)) :=
    fun B => (S.pi0_theta.app B).inv
  let toFun : ∀ B : S.AnAlg.Obj,
      S.AnAlg.Hom B (S.G.obj (S.iotaCn.obj A)) → S.AnAlg.Hom B (S.iotaAn.obj A) :=
    fun B f =>
      S.adjPi0An.homEquiv B A
        (S.CRing.comp
          (S.adjPi0Cn.homEquivInv (S.theta.obj B) A (S.adjG.homEquivInv B (S.iotaCn.obj A) f))
          (ptInv B))
  let invFun : ∀ B : S.AnAlg.Obj,
      S.AnAlg.Hom B (S.iotaAn.obj A) → S.AnAlg.Hom B (S.G.obj (S.iotaCn.obj A)) :=
    fun B g =>
      S.adjG.homEquiv B (S.iotaCn.obj A)
        (S.adjPi0Cn.homEquiv (S.theta.obj B) A
          (S.CRing.comp (S.adjPi0An.homEquivInv B A g) (ptHom B)))
  yonedaIso toFun invFun
    (fun B f => by
      dsimp only [toFun, invFun]
      have hih : S.CRing.comp (ptInv B) (ptHom B) = S.CRing.id (S.pi0Cn.obj (S.theta.obj B)) :=
        (S.pi0_theta.app B).inv_hom
      rw [S.adjPi0An.left_inv, S.CRing.assoc, hih, S.CRing.comp_id,
          S.adjPi0Cn.right_inv, S.adjG.right_inv])
    (fun B g => by
      dsimp only [toFun, invFun]
      have hhi : S.CRing.comp (ptHom B) (ptInv B) = S.CRing.id (S.pi0An.obj B) :=
        (S.pi0_theta.app B).hom_inv
      rw [S.adjG.left_inv, S.adjPi0Cn.left_inv, S.CRing.assoc, hhi,
          S.CRing.comp_id, S.adjPi0An.right_inv])
    (fun {B1 B2} h f => by
      dsimp only [toFun]
      have hnat : S.CRing.comp (ptInv B2) (S.pi0An.map h) =
          S.CRing.comp (S.pi0Cn.map (S.theta.map h)) (ptInv B1) :=
        natIso_inv_naturality S.pi0_theta h
      rw [adj_nat_left_inv S.adjG h f,
          adj_nat_left_inv S.adjPi0Cn (S.theta.map h),
          S.CRing.assoc,
          ← hnat,
          ← S.CRing.assoc,
          S.adjPi0An.naturality_left h])
    (fun {B1 B2} h g => by
      dsimp only [invFun]
      have hnat : S.CRing.comp (ptHom B2) (S.pi0Cn.map (S.theta.map h)) =
          S.CRing.comp (S.pi0An.map h) (ptHom B1) :=
        S.pi0_theta.naturality h
      rw [adj_nat_left_inv S.adjPi0An h g,
          S.CRing.assoc,
          ← hnat,
          ← S.CRing.assoc,
          S.adjPi0Cn.naturality_left (S.theta.map h),
          S.adjG.naturality_left h])

private def pi0LeftAdjointOnDiscreteIso (S : AdjunctionWithDiscrete) (A : S.CRing.Obj) :
    CatIso S.CRing (S.pi0An.obj (S.L.obj (S.iotaCn.obj A))) A :=
  let tiHom : ∀ D : S.CRing.Obj, S.CnAlg.Hom (S.theta.obj (S.iotaAn.obj D)) (S.iotaCn.obj D) :=
    fun D => (S.theta_iota.app D).hom
  let tiInv : ∀ D : S.CRing.Obj, S.CnAlg.Hom (S.iotaCn.obj D) (S.theta.obj (S.iotaAn.obj D)) :=
    fun D => (S.theta_iota.app D).inv
  let piHom : S.CRing.Hom (S.pi0Cn.obj (S.iotaCn.obj A)) A := (S.pi0_iotaCn.app A).hom
  let piInv : S.CRing.Hom A (S.pi0Cn.obj (S.iotaCn.obj A)) := (S.pi0_iotaCn.app A).inv
  let toFun : ∀ D : S.CRing.Obj,
      S.CRing.Hom (S.pi0An.obj (S.L.obj (S.iotaCn.obj A))) D → S.CRing.Hom A D :=
    fun D f =>
      S.CRing.comp
        (S.adjPi0Cn.homEquivInv (S.iotaCn.obj A) D
          (S.CnAlg.comp (tiHom D)
            (S.adjL.homEquiv (S.iotaCn.obj A) (S.iotaAn.obj D)
              (S.adjPi0An.homEquiv (S.L.obj (S.iotaCn.obj A)) D f))))
        piInv
  let invFun : ∀ D : S.CRing.Obj,
      S.CRing.Hom A D → S.CRing.Hom (S.pi0An.obj (S.L.obj (S.iotaCn.obj A))) D :=
    fun D g =>
      S.adjPi0An.homEquivInv (S.L.obj (S.iotaCn.obj A)) D
        (S.adjL.homEquivInv (S.iotaCn.obj A) (S.iotaAn.obj D)
          (S.CnAlg.comp (tiInv D)
            (S.adjPi0Cn.homEquiv (S.iotaCn.obj A) D
              (S.CRing.comp g piHom))))
  coYonedaIso toFun invFun
    (fun D f => by
      dsimp only [toFun, invFun]
      have hpi : S.CRing.comp piInv piHom = S.CRing.id (S.pi0Cn.obj (S.iotaCn.obj A)) :=
        (S.pi0_iotaCn.app A).inv_hom
      have hti : S.CnAlg.comp (tiInv D) (tiHom D) = S.CnAlg.id (S.theta.obj (S.iotaAn.obj D)) :=
        (S.theta_iota.app D).inv_hom
      rw [S.CRing.assoc, hpi, S.CRing.comp_id,
          S.adjPi0Cn.right_inv, ← S.CnAlg.assoc, hti, S.CnAlg.id_comp,
          S.adjL.left_inv, S.adjPi0An.left_inv])
    (fun D g => by
      dsimp only [toFun, invFun]
      have hpi : S.CRing.comp piHom piInv = S.CRing.id A := (S.pi0_iotaCn.app A).hom_inv
      have hti : S.CnAlg.comp (tiHom D) (tiInv D) = S.CnAlg.id (S.iotaCn.obj D) :=
        (S.theta_iota.app D).hom_inv
      rw [S.adjPi0An.right_inv, S.adjL.right_inv, ← S.CnAlg.assoc, hti,
          S.CnAlg.id_comp, S.adjPi0Cn.left_inv, S.CRing.assoc, hpi, S.CRing.comp_id])
    (fun {D1 D2} k f => by
      dsimp only [toFun]
      have hnat : S.CnAlg.comp (tiHom D2) (S.theta.map (S.iotaAn.map k)) =
          S.CnAlg.comp (S.iotaCn.map k) (tiHom D1) :=
        S.theta_iota.naturality k
      rw [S.adjPi0An.naturality_right k f,
          S.adjL.naturality_right (S.iotaAn.map k),
          ← S.CnAlg.assoc,
          hnat,
          S.CnAlg.assoc,
          adj_nat_right_inv S.adjPi0Cn k,
          S.CRing.assoc])
    (fun {D1 D2} k g => by
      dsimp only [invFun]
      have hnat : S.CnAlg.comp (tiInv D2) (S.iotaCn.map k) =
          S.CnAlg.comp (S.theta.map (S.iotaAn.map k)) (tiInv D1) :=
        natIso_inv_naturality S.theta_iota k
      rw [S.CRing.assoc,
          S.adjPi0Cn.naturality_right k,
          ← S.CnAlg.assoc,
          hnat,
          S.CnAlg.assoc,
          adj_nat_right_inv S.adjL (S.iotaAn.map k),
          adj_nat_right_inv S.adjPi0An k])

private theorem part1_proof : part1_general_adjunction_analysis := by
  refine ⟨?_, ?_, ?_⟩
  · intro S A
    exact ⟨rightAdjointOnDiscreteIso S A⟩
  · intro S A
    exact ⟨pi0LeftAdjointOnDiscreteIso S A⟩
  · intro S A he B
    rcases he with ⟨e⟩
    refine ⟨{
      toFun := fun f => S.adjL.homEquiv (S.iotaCn.obj A) B (S.AnAlg.comp f e.hom)
      invFun := fun g => S.AnAlg.comp (S.adjL.homEquivInv (S.iotaCn.obj A) B g) e.inv
      left_inv := fun f => by
        rw [S.adjL.left_inv, S.AnAlg.assoc, e.hom_inv, S.AnAlg.comp_id]
      right_inv := fun g => by
        rw [S.AnAlg.assoc, e.inv_hom, S.AnAlg.comp_id, S.adjL.right_inv]
    }⟩

/-! ## Part 2: Concrete Non-Degenerate Positive-Characteristic Counterexample -/

private structure F2Vec where
  car : Type
  zero : car
  add : car → car → car
  zero_add : ∀ x : car, add zero x = x
  add_zero : ∀ x : car, add x zero = x
  add_comm : ∀ x y : car, add x y = add y x
  add_assoc : ∀ x y z : car, add (add x y) z = add x (add y z)

private structure F2Hom (V W : F2Vec) where
  fn : V.car → W.car
  map_zero : fn V.zero = W.zero
  map_add : ∀ x y : V.car, fn (V.add x y) = W.add (fn x) (fn y)

private theorem F2Hom.ext {V W : F2Vec} {f g : F2Hom V W} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f
  cases g
  have hfn : _ = _ := funext h
  cases hfn
  rfl

private def f2Id (V : F2Vec) : F2Hom V V where
  fn x := x
  map_zero := rfl
  map_add _ _ := rfl

private def f2Comp {U V W : F2Vec} (g : F2Hom V W) (f : F2Hom U V) : F2Hom U W where
  fn x := g.fn (f.fn x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]

private def zeroVec : F2Vec where
  car := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  add_assoc _ _ _ := rfl

private def f2One : F2Vec where
  car := Bool
  zero := false
  add := xor
  zero_add b := by cases b <;> rfl
  add_zero b := by cases b <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

private def prodVec (V W : F2Vec) : F2Vec where
  car := V.car × W.car
  zero := (V.zero, W.zero)
  add p q := (V.add p.1 q.1, W.add p.2 q.2)
  zero_add p := by
    cases p
    exact Prod.ext (V.zero_add _) (W.zero_add _)
  add_zero p := by
    cases p
    exact Prod.ext (V.add_zero _) (W.add_zero _)
  add_comm p q := by
    cases p; cases q
    exact Prod.ext (V.add_comm _ _) (W.add_comm _ _)
  add_assoc p q r := by
    cases p; cases q; cases r
    exact Prod.ext (V.add_assoc _ _ _) (W.add_assoc _ _ _)

private def zeroHom (V W : F2Vec) : F2Hom V W where
  fn _ := W.zero
  map_zero := rfl
  map_add _ _ := (W.add_zero W.zero).symm

private def inrHom (V W : F2Vec) : F2Hom W (prodVec V W) where
  fn w := (V.zero, w)
  map_zero := rfl
  map_add _ _ := Prod.ext (V.add_zero V.zero).symm rfl

private def proj2Hom (V W : F2Vec) : F2Hom (prodVec V W) W where
  fn p := p.2
  map_zero := rfl
  map_add _ _ := rfl

private def prodMapHom {V1 V2 W1 W2 : F2Vec} (f : F2Hom V1 V2) (g : F2Hom W1 W2) :
    F2Hom (prodVec V1 W1) (prodVec V2 W2) where
  fn p := (f.fn p.1, g.fn p.2)
  map_zero := Prod.ext f.map_zero g.map_zero
  map_add p q := Prod.ext (f.map_add p.1 q.1) (g.map_add p.2 q.2)

private def sumElimHom {V W U : F2Vec} (f : F2Hom V U) (g : F2Hom W U) :
    F2Hom (prodVec V W) U where
  fn p := U.add (f.fn p.1) (g.fn p.2)
  map_zero := by
    dsimp only [prodVec]
    rw [f.map_zero, g.map_zero, U.zero_add]
  map_add p q := by
    cases p with
    | mk p1 p2 =>
      cases q with
      | mk q1 q2 =>
        dsimp only [prodVec]
        rw [f.map_add p1 q1, g.map_add p2 q2]
        rw [U.add_assoc, ← U.add_assoc (f.fn q1), U.add_comm (f.fn q1) (g.fn p2),
            U.add_assoc, ← U.add_assoc]

private def pairIntroHom {U V W : F2Vec} (f : F2Hom U V) (g : F2Hom U W) :
    F2Hom U (prodVec V W) where
  fn u := (f.fn u, g.fn u)
  map_zero := Prod.ext f.map_zero g.map_zero
  map_add x y := Prod.ext (f.map_add x y) (g.map_add x y)

private def f2Cat : Cat.{1} where
  Obj := F2Vec
  Hom := F2Hom
  id := f2Id
  comp := f2Comp
  id_comp _ := F2Hom.ext (fun _ => rfl)
  comp_id _ := F2Hom.ext (fun _ => rfl)
  assoc _ _ _ := F2Hom.ext (fun _ => rfl)

private def pairCat : Cat.{1} where
  Obj := F2Vec × F2Vec
  Hom X Y := F2Hom X.1 Y.1 × F2Hom X.2 Y.2
  id X := (f2Id X.1, f2Id X.2)
  comp g f := (f2Comp g.1 f.1, f2Comp g.2 f.2)
  id_comp _ := Prod.ext (F2Hom.ext (fun _ => rfl)) (F2Hom.ext (fun _ => rfl))
  comp_id _ := Prod.ext (F2Hom.ext (fun _ => rfl)) (F2Hom.ext (fun _ => rfl))
  assoc _ _ _ := Prod.ext (F2Hom.ext (fun _ => rfl)) (F2Hom.ext (fun _ => rfl))

private structure ArrObj where
  v0 : F2Vec
  v1 : F2Vec
  alpha : F2Hom v0 v1

private structure ArrHom (X Y : ArrObj) where
  f0 : F2Hom X.v0 Y.v0
  f1 : F2Hom X.v1 Y.v1
  comm : ∀ x : X.v0.car, f1.fn (X.alpha.fn x) = Y.alpha.fn (f0.fn x)

private theorem ArrHom.ext {X Y : ArrObj} {u v : ArrHom X Y}
    (h0 : ∀ x, u.f0.fn x = v.f0.fn x) (h1 : ∀ y, u.f1.fn y = v.f1.fn y) : u = v := by
  cases u
  cases v
  have hf0 : _ = _ := F2Hom.ext h0
  have hf1 : _ = _ := F2Hom.ext h1
  cases hf0
  cases hf1
  rfl

private def arrCat : Cat.{1} where
  Obj := ArrObj
  Hom := ArrHom
  id X := ⟨f2Id X.v0, f2Id X.v1, fun _ => rfl⟩
  comp g f := ⟨f2Comp g.f0 f.f0, f2Comp g.f1 f.f1, fun x => by
    dsimp only [f2Comp]
    rw [f.comm, g.comm]⟩
  id_comp _ := ArrHom.ext (fun _ => rfl) (fun _ => rfl)
  comp_id _ := ArrHom.ext (fun _ => rfl) (fun _ => rfl)
  assoc _ _ _ := ArrHom.ext (fun _ => rfl) (fun _ => rfl)

private def ceTheta : Functor arrCat pairCat where
  obj X := (X.v0, X.v1)
  map f := (f.f0, f.f1)
  map_id _ := rfl
  map_comp _ _ := rfl

private def ceIotaAn : Functor f2Cat arrCat where
  obj A := ⟨A, zeroVec, zeroHom A zeroVec⟩
  map f := ⟨f, f2Id zeroVec, fun _ => rfl⟩
  map_id _ := ArrHom.ext (fun _ => rfl) (fun _ => rfl)
  map_comp _ _ := ArrHom.ext (fun _ => rfl) (fun _ => rfl)

private def cePi0An : Functor arrCat f2Cat where
  obj X := X.v0
  map f := f.f0
  map_id _ := rfl
  map_comp _ _ := rfl

private def ceIotaCn : Functor f2Cat pairCat where
  obj A := (A, zeroVec)
  map f := (f, f2Id zeroVec)
  map_id _ := rfl
  map_comp _ _ := rfl

private def cePi0Cn : Functor pairCat f2Cat where
  obj C := C.1
  map f := f.1
  map_id _ := rfl
  map_comp _ _ := rfl

private def ceL : Functor pairCat arrCat where
  obj C := ⟨C.1, prodVec C.2 C.1, inrHom C.2 C.1⟩
  map f := ⟨f.1, prodMapHom f.2 f.1, fun _ => Prod.ext f.2.map_zero rfl⟩
  map_id _ := ArrHom.ext (fun _ => rfl) (fun _ => rfl)
  map_comp _ _ := ArrHom.ext (fun _ => rfl) (fun _ => rfl)

private def ceG : Functor pairCat arrCat where
  obj C := ⟨prodVec C.1 C.2, C.2, proj2Hom C.1 C.2⟩
  map f := ⟨prodMapHom f.1 f.2, f.2, fun _ => rfl⟩
  map_id _ := ArrHom.ext (fun _ => rfl) (fun _ => rfl)
  map_comp _ _ := ArrHom.ext (fun _ => rfl) (fun _ => rfl)

private def counterexampleSystem : AdjunctionWithDiscrete where
  CRing := f2Cat
  AnAlg := arrCat
  CnAlg := pairCat
  theta := ceTheta
  L := ceL
  G := ceG
  adjL := {
    homEquiv := fun C _ f =>
      (f.f0, {
        fn := fun y => f.f1.fn (y, C.1.zero)
        map_zero := f.f1.map_zero
        map_add := fun y1 y2 => by
          have h := f.f1.map_add (y1, C.1.zero) (y2, C.1.zero)
          dsimp only [ceL, prodVec] at h
          rw [C.1.add_zero] at h
          exact h
      })
    homEquivInv := fun _ B g =>
      ⟨g.1, sumElimHom g.2 (f2Comp B.alpha g.1), fun x => by
        dsimp only [ceL, sumElimHom, inrHom, f2Comp]
        exact (congrArg (fun z => B.v1.add z (B.alpha.fn (g.1.fn x))) g.2.map_zero).trans
          (B.v1.zero_add (B.alpha.fn (g.1.fn x)))⟩
    left_inv := fun C B f => ArrHom.ext (fun _ => rfl) (fun p => by
      dsimp only [ceL, sumElimHom, f2Comp]
      have hcomm : f.f1.fn (C.2.zero, p.2) = B.alpha.fn (f.f0.fn p.2) := f.comm p.2
      have hadd := f.f1.map_add (p.1, C.1.zero) (C.2.zero, p.2)
      dsimp only [ceL, prodVec] at hadd
      have hpair : (C.2.add p.1 C.2.zero, C.1.add C.1.zero p.2) = p :=
        Prod.ext (C.2.add_zero p.1) (C.1.zero_add p.2)
      rw [hpair] at hadd
      exact (congrArg (B.v1.add (f.f1.fn (p.1, C.1.zero))) hcomm.symm).trans hadd.symm)
    right_inv := fun _ B g => Prod.ext (F2Hom.ext (fun _ => rfl)) (F2Hom.ext (fun y => by
      dsimp only [ceTheta, sumElimHom, f2Comp]
      have h1 : B.alpha.fn (g.1.fn _) = B.v1.zero :=
        (congrArg B.alpha.fn g.1.map_zero).trans B.alpha.map_zero
      exact (congrArg (B.v1.add (g.2.fn y)) h1).trans (B.v1.add_zero (g.2.fn y))))
    naturality_left := fun h f => Prod.ext (F2Hom.ext (fun _ => rfl)) (F2Hom.ext (fun y => by
      dsimp only [arrCat, pairCat, ceL, f2Comp, prodMapHom]
      exact congrArg (fun z => f.f1.fn (h.2.fn y, z)) h.1.map_zero))
    naturality_right := fun _ _ => Prod.ext (F2Hom.ext (fun _ => rfl)) (F2Hom.ext (fun _ => rfl))
  }
  adjG := {
    homEquiv := fun B _ f =>
      ⟨pairIntroHom f.1 (f2Comp f.2 B.alpha), f.2, fun _ => rfl⟩
    homEquivInv := fun _ _ g =>
      ({
        fn := fun x => (g.f0.fn x).1
        map_zero := congrArg Prod.fst g.f0.map_zero
        map_add := fun x y => congrArg Prod.fst (g.f0.map_add x y)
      }, g.f1)
    left_inv := fun _ _ _ => Prod.ext (F2Hom.ext (fun _ => rfl)) (F2Hom.ext (fun _ => rfl))
    right_inv := fun _ _ g => ArrHom.ext (fun x => by
      dsimp only [pairIntroHom, f2Comp]
      have hc := g.comm x
      dsimp only [ceG, proj2Hom] at hc
      exact Prod.ext rfl hc) (fun _ => rfl)
    naturality_left := fun h f => ArrHom.ext (fun x => by
      dsimp only [arrCat, pairCat, ceTheta, f2Comp, pairIntroHom]
      exact Prod.ext rfl (congrArg f.2.fn (h.comm x))) (fun _ => rfl)
    naturality_right := fun _ _ => ArrHom.ext (fun _ => rfl) (fun _ => rfl)
  }
  iotaAn := ceIotaAn
  pi0An := cePi0An
  adjPi0An := {
    homEquiv := fun B _ f => ⟨f, zeroHom B.v1 zeroVec, fun _ => rfl⟩
    homEquivInv := fun _ _ g => g.f0
    left_inv := fun _ _ _ => F2Hom.ext (fun _ => rfl)
    right_inv := fun _ _ _ => ArrHom.ext (fun _ => rfl) (fun _ => rfl)
    naturality_left := fun _ _ => ArrHom.ext (fun _ => rfl) (fun _ => rfl)
    naturality_right := fun _ _ => ArrHom.ext (fun _ => rfl) (fun _ => rfl)
  }
  iotaCn := ceIotaCn
  pi0Cn := cePi0Cn
  adjPi0Cn := {
    homEquiv := fun C _ f => (f, zeroHom C.2 zeroVec)
    homEquivInv := fun _ _ g => g.1
    left_inv := fun _ _ _ => F2Hom.ext (fun _ => rfl)
    right_inv := fun _ _ _ => Prod.ext (F2Hom.ext (fun _ => rfl)) (F2Hom.ext (fun _ => rfl))
    naturality_left := fun _ _ => Prod.ext (F2Hom.ext (fun _ => rfl)) (F2Hom.ext (fun _ => rfl))
    naturality_right := fun _ _ => Prod.ext (F2Hom.ext (fun _ => rfl)) (F2Hom.ext (fun _ => rfl))
  }
  theta_iota := {
    app := fun A => ⟨pairCat.id (A, zeroVec), pairCat.id (A, zeroVec),
      pairCat.id_comp _, pairCat.id_comp _⟩
    naturality := fun _ => by
      dsimp only [compFunctor, ceTheta, ceIotaAn, ceIotaCn]
      exact Prod.ext (F2Hom.ext (fun _ => rfl)) (F2Hom.ext (fun _ => rfl))
  }
  pi0_theta := {
    app := fun X => ⟨f2Cat.id X.v0, f2Cat.id X.v0, f2Cat.id_comp _, f2Cat.id_comp _⟩
    naturality := fun _ => by
      dsimp only [compFunctor, cePi0Cn, ceTheta, cePi0An]
      exact F2Hom.ext (fun _ => rfl)
  }
  pi0_iotaCn := {
    app := fun A => ⟨f2Cat.id A, f2Cat.id A, f2Cat.id_comp _, f2Cat.id_comp _⟩
    naturality := fun _ => by
      dsimp only [compFunctor, cePi0Cn, ceIotaCn, idFunctor]
      exact F2Hom.ext (fun _ => rfl)
  }

private theorem part2_proof : part2_left_adjoint_not_identity_witness := by
  refine ⟨counterexampleSystem, (f2One : counterexampleSystem.CRing.Obj), ?_, ?_, ?_⟩
  · exact ⟨rightAdjointOnDiscreteIso counterexampleSystem (f2One : counterexampleSystem.CRing.Obj)⟩
  · exact ⟨pi0LeftAdjointOnDiscreteIso counterexampleSystem (f2One : counterexampleSystem.CRing.Obj)⟩
  · intro hne
    rcases hne with ⟨e⟩
    have hinv := e.inv_hom
    have htrue : e.inv.f1.fn (e.hom.f1.fn (PUnit.unit, true)) = (PUnit.unit, true) := by
      have h1 := congrArg (fun (u : ArrHom _ _) => u.f1.fn (PUnit.unit, true)) hinv
      exact h1
    have hfalse : e.inv.f1.fn (e.hom.f1.fn (PUnit.unit, false)) = (PUnit.unit, false) := by
      have h1 := congrArg (fun (u : ArrHom _ _) => u.f1.fn (PUnit.unit, false)) hinv
      exact h1
    have heq : e.hom.f1.fn (PUnit.unit, true) = e.hom.f1.fn (PUnit.unit, false) := rfl
    rw [heq] at htrue
    have hpair : (PUnit.unit, true) = (PUnit.unit, false) := htrue.symm.trans hfalse
    have htf : true = false := congrArg Prod.snd hpair
    exact Bool.noConfusion htf

/-! ## Part 3: Equivalence Regime (Both Adjoints Are Identity on Discrete Objects) -/

private theorem equiv_inv_faithful {C D : Cat.{1}} {F : Functor C D} (E : IsEquivalence F)
    {X Y : D.Obj} {u v : D.Hom X Y} (h : E.inv.map u = E.inv.map v) : u = v := by
  let cHom : ∀ Z : D.Obj, D.Hom (F.obj (E.inv.obj Z)) Z := fun Z => (E.counitIso.app Z).hom
  let cInv : ∀ Z : D.Obj, D.Hom Z (F.obj (E.inv.obj Z)) := fun Z => (E.counitIso.app Z).inv
  have hu : D.comp (cHom Y) (F.map (E.inv.map u)) = D.comp u (cHom X) := E.counitIso.naturality u
  have hv : D.comp (cHom Y) (F.map (E.inv.map v)) = D.comp v (cHom X) := E.counitIso.naturality v
  have h1 : D.comp u (cHom X) = D.comp v (cHom X) := by
    rw [← hu, ← hv, h]
  have hhi : D.comp (cHom X) (cInv X) = D.id X := (E.counitIso.app X).hom_inv
  have h2 := congrArg (fun w => D.comp w (cInv X)) h1
  rw [D.assoc, D.assoc, hhi, D.comp_id, D.comp_id] at h2
  exact h2

private theorem equiv_full {C D : Cat.{1}} {F : Functor C D} (E : IsEquivalence F)
    {X Y : C.Obj} (h : D.Hom (F.obj X) (F.obj Y)) :
    F.map (C.comp (E.unitIso.app Y).inv (C.comp (E.inv.map h) (E.unitIso.app X).hom)) = h := by
  apply equiv_inv_faithful E
  let uHom : ∀ Z : C.Obj, C.Hom Z (E.inv.obj (F.obj Z)) := fun Z => (E.unitIso.app Z).hom
  let uInv : ∀ Z : C.Obj, C.Hom (E.inv.obj (F.obj Z)) Z := fun Z => (E.unitIso.app Z).inv
  let k : C.Hom X Y := C.comp (uInv Y) (C.comp (E.inv.map h) (uHom X))
  have hnat : C.comp (uHom Y) k = C.comp (E.inv.map (F.map k)) (uHom X) := E.unitIso.naturality k
  have hhiY : C.comp (uHom Y) (uInv Y) = C.id (E.inv.obj (F.obj Y)) := (E.unitIso.app Y).hom_inv
  have hhiX : C.comp (uHom X) (uInv X) = C.id (E.inv.obj (F.obj X)) := (E.unitIso.app X).hom_inv
  have hlhs : C.comp (uHom Y) k = C.comp (E.inv.map h) (uHom X) := by
    dsimp only [k]
    rw [← C.assoc, hhiY, C.id_comp]
  rw [hlhs] at hnat
  have hcancel := congrArg (fun w => C.comp w (uInv X)) hnat
  rw [C.assoc, C.assoc, hhiX, C.comp_id, C.comp_id] at hcancel
  exact hcancel.symm

private def leftAdjointOnDiscreteOfEquiv (S : AdjunctionWithDiscrete)
    (E : IsEquivalence S.theta) (A : S.CRing.Obj) :
    CatIso S.AnAlg (S.L.obj (S.iotaCn.obj A)) (S.iotaAn.obj A) :=
  let uHom : ∀ X : S.AnAlg.Obj, S.AnAlg.Hom X (E.inv.obj (S.theta.obj X)) :=
    fun X => (E.unitIso.app X).hom
  let uInv : ∀ X : S.AnAlg.Obj, S.AnAlg.Hom (E.inv.obj (S.theta.obj X)) X :=
    fun X => (E.unitIso.app X).inv
  let tHom : S.CnAlg.Hom (S.theta.obj (S.iotaAn.obj A)) (S.iotaCn.obj A) :=
    (S.theta_iota.app A).hom
  let tInv : S.CnAlg.Hom (S.iotaCn.obj A) (S.theta.obj (S.iotaAn.obj A)) :=
    (S.theta_iota.app A).inv
  let toFun : ∀ B : S.AnAlg.Obj,
      S.AnAlg.Hom (S.L.obj (S.iotaCn.obj A)) B → S.AnAlg.Hom (S.iotaAn.obj A) B :=
    fun B f =>
      S.AnAlg.comp (uInv B)
        (S.AnAlg.comp
          (E.inv.map (S.CnAlg.comp (S.adjL.homEquiv (S.iotaCn.obj A) B f) tHom))
          (uHom (S.iotaAn.obj A)))
  let invFun : ∀ B : S.AnAlg.Obj,
      S.AnAlg.Hom (S.iotaAn.obj A) B → S.AnAlg.Hom (S.L.obj (S.iotaCn.obj A)) B :=
    fun B g =>
      S.adjL.homEquivInv (S.iotaCn.obj A) B
        (S.CnAlg.comp (S.theta.map g) tInv)
  coYonedaIso toFun invFun
    (fun B f => by
      dsimp only [toFun, invFun]
      have hfull : S.theta.map (S.AnAlg.comp (uInv B)
          (S.AnAlg.comp
            (E.inv.map (S.CnAlg.comp (S.adjL.homEquiv (S.iotaCn.obj A) B f) tHom))
            (uHom (S.iotaAn.obj A)))) =
          S.CnAlg.comp (S.adjL.homEquiv (S.iotaCn.obj A) B f) tHom :=
        equiv_full E (S.CnAlg.comp (S.adjL.homEquiv (S.iotaCn.obj A) B f) tHom)
      have hth : S.CnAlg.comp tHom tInv = S.CnAlg.id (S.iotaCn.obj A) := (S.theta_iota.app A).hom_inv
      rw [hfull, S.CnAlg.assoc, hth, S.CnAlg.comp_id, S.adjL.left_inv])
    (fun B g => by
      dsimp only [toFun, invFun]
      have hti : S.CnAlg.comp tInv tHom = S.CnAlg.id (S.theta.obj (S.iotaAn.obj A)) :=
        (S.theta_iota.app A).inv_hom
      have hnat : S.AnAlg.comp (uHom B) g =
          S.AnAlg.comp (E.inv.map (S.theta.map g)) (uHom (S.iotaAn.obj A)) :=
        E.unitIso.naturality g
      have hui : S.AnAlg.comp (uInv B) (uHom B) = S.AnAlg.id B := (E.unitIso.app B).inv_hom
      rw [S.adjL.right_inv, S.CnAlg.assoc, hti, S.CnAlg.comp_id, ← hnat, ← S.AnAlg.assoc,
          hui, S.AnAlg.id_comp])
    (fun {B1 B2} k f => by
      dsimp only [toFun]
      have hnat : S.AnAlg.comp (uInv B2) (E.inv.map (S.theta.map k)) =
          S.AnAlg.comp k (uInv B1) :=
        natIso_inv_naturality E.unitIso k
      rw [S.adjL.naturality_right k f, S.CnAlg.assoc, E.inv.map_comp, S.AnAlg.assoc,
          ← S.AnAlg.assoc (uInv B2), hnat, S.AnAlg.assoc])
    (fun {B1 B2} k g => by
      dsimp only [invFun]
      rw [S.theta.map_comp, S.CnAlg.assoc, adj_nat_right_inv S.adjL k])

private theorem part3_proof : part3_equivalence_implies_both_identity := by
  intro S hE A
  rcases hE with ⟨E⟩
  exact ⟨⟨leftAdjointOnDiscreteOfEquiv S E A⟩, ⟨rightAdjointOnDiscreteIso S A⟩⟩

end OMA.P_mo_470320

theorem OMA.solution : type_of% @OMA.S_mo_470320.main :=
  ⟨OMA.P_mo_470320.part1_proof,
   OMA.P_mo_470320.part2_proof,
   OMA.P_mo_470320.part3_proof⟩
