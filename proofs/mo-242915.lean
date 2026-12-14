import OMAStatements.S_mo_242915

namespace OMA.P_mo_242915

open OMA.S_mo_242915

/-! ## Helper lemmas on eqToIso and morphism extensionality -/

private theorem strictEqHom_ext {X Y : SmallCat} {F G : CatFunctor X Y}
    {a b : StrictEqObj F G} {u v : StrictEqHom a b} (h : u.hom = v.hom) : u = v := by
  cases u; cases v; cases h; rfl

private theorem homotopyEqHom_ext {X Y : SmallCat} {F G : CatFunctor X Y}
    {a b : HomotopyEqObj F G} {u v : HomotopyEqHom a b} (h : u.hom = v.hom) : u = v := by
  cases u; cases v; cases h; rfl

private theorem eqToIso_prod_fst {C D : SmallCat} {p q : (prodCat C D).Obj} (h : p = q) :
    ((eqToIso (C := prodCat C D) h).hom).1 = (eqToIso (C := C) (congrArg Prod.fst h)).hom := by
  cases h; rfl

private theorem eqToIso_prod_snd {C D : SmallCat} {p q : (prodCat C D).Obj} (h : p = q) :
    ((eqToIso (C := prodCat C D) h).hom).2 = (eqToIso (C := D) (congrArg Prod.snd h)).hom := by
  cases h; rfl

/-! ## Part 1: Exact Necessary and Sufficient Criterion -/

private def liftIsoInHEq {X Y : SmallCat} {F G : CatFunctor X Y}
    (L : ClovenEqIsoLifting F G) (a : HomotopyEqObj F G) :
    CatIso (homotopyEqCat F G) a ((eqToHomotopyEq F G).obj (L.liftObj a)) where
  hom := ⟨(L.liftIso a).hom, L.liftComm a⟩
  inv := ⟨(L.liftIso a).inv, by
    have hcomm := L.liftComm a
    have hF : Y.comp (F.map (L.liftIso a).inv) (F.map (L.liftIso a).hom) = Y.id (F.obj (L.liftObj a).val) := by
      rw [← F.map_comp, (L.liftIso a).inv_hom, F.map_id]
    have hG : Y.comp (G.map (L.liftIso a).hom) (G.map (L.liftIso a).inv) = Y.id (G.obj a.val) := by
      rw [← G.map_comp, (L.liftIso a).hom_inv, G.map_id]
    calc Y.comp (F.map (L.liftIso a).inv) a.iso.hom
        = Y.comp (F.map (L.liftIso a).inv) (Y.comp a.iso.hom (Y.id (G.obj a.val))) := by
            rw [Y.comp_id]
      _ = Y.comp (F.map (L.liftIso a).inv)
            (Y.comp a.iso.hom (Y.comp (G.map (L.liftIso a).hom) (G.map (L.liftIso a).inv))) := by
            rw [hG]
      _ = Y.comp (F.map (L.liftIso a).inv)
            (Y.comp (Y.comp a.iso.hom (G.map (L.liftIso a).hom)) (G.map (L.liftIso a).inv)) := by
            rw [Y.comp_assoc]
      _ = Y.comp (F.map (L.liftIso a).inv)
            (Y.comp (Y.comp (F.map (L.liftIso a).hom) (eqToIso (L.liftObj a).eq).hom)
              (G.map (L.liftIso a).inv)) := by
            rw [← hcomm]
      _ = Y.comp (Y.comp (F.map (L.liftIso a).inv) (F.map (L.liftIso a).hom))
            (Y.comp (eqToIso (L.liftObj a).eq).hom (G.map (L.liftIso a).inv)) := by
            simp only [Y.comp_assoc]
      _ = Y.comp (eqToIso (L.liftObj a).eq).hom (G.map (L.liftIso a).inv) := by
            rw [hF, Y.id_comp]⟩
  hom_inv := homotopyEqHom_ext (L.liftIso a).hom_inv
  inv_hom := homotopyEqHom_ext (L.liftIso a).inv_hom

private def liftingToEquiv {X Y : SmallCat} {F G : CatFunctor X Y}
    (L : ClovenEqIsoLifting F G) : IsCatEquiv (eqToHomotopyEq F G) where
  inv :=
    { obj := fun a => L.liftObj a
      map := fun {a b} u =>
        let compH := (homotopyEqCat F G).comp (liftIsoInHEq L a).inv
          ((homotopyEqCat F G).comp u (liftIsoInHEq L b).hom)
        ⟨compH.hom, compH.comm⟩
      map_id := fun a => by
        apply strictEqHom_ext
        change X.comp (L.liftIso a).inv (X.comp (X.id a.val) (L.liftIso a).hom) =
          X.id (L.liftObj a).val
        rw [X.id_comp, (L.liftIso a).inv_hom]
      map_comp := fun {a b c} u v => by
        apply strictEqHom_ext
        change X.comp (L.liftIso a).inv (X.comp (X.comp u.hom v.hom) (L.liftIso c).hom) =
          X.comp (X.comp (L.liftIso a).inv (X.comp u.hom (L.liftIso b).hom))
            (X.comp (L.liftIso b).inv (X.comp v.hom (L.liftIso c).hom))
        calc X.comp (L.liftIso a).inv (X.comp (X.comp u.hom v.hom) (L.liftIso c).hom)
            = X.comp (L.liftIso a).inv (X.comp u.hom (X.comp (X.id b.val) (X.comp v.hom (L.liftIso c).hom))) := by
                rw [X.id_comp, X.comp_assoc]
          _ = X.comp (L.liftIso a).inv
                (X.comp u.hom (X.comp (X.comp (L.liftIso b).hom (L.liftIso b).inv)
                  (X.comp v.hom (L.liftIso c).hom))) := by
                rw [(L.liftIso b).hom_inv]
          _ = X.comp (X.comp (L.liftIso a).inv (X.comp u.hom (L.liftIso b).hom))
                (X.comp (L.liftIso b).inv (X.comp v.hom (L.liftIso c).hom)) := by
                simp only [X.comp_assoc] }
  unit :=
    { app := fun a =>
        let e := liftIsoInHEq L ((eqToHomotopyEq F G).obj a)
        { hom := ⟨e.hom.hom, e.hom.comm⟩
          inv := ⟨e.inv.hom, e.inv.comm⟩
          hom_inv := strictEqHom_ext (L.liftIso ((eqToHomotopyEq F G).obj a)).hom_inv
          inv_hom := strictEqHom_ext (L.liftIso ((eqToHomotopyEq F G).obj a)).inv_hom }
      naturality := fun {a b} u => by
        apply strictEqHom_ext
        change X.comp u.hom (L.liftIso ((eqToHomotopyEq F G).obj b)).hom =
          X.comp (L.liftIso ((eqToHomotopyEq F G).obj a)).hom
            (X.comp (L.liftIso ((eqToHomotopyEq F G).obj a)).inv
              (X.comp u.hom (L.liftIso ((eqToHomotopyEq F G).obj b)).hom))
        rw [← X.comp_assoc, (L.liftIso ((eqToHomotopyEq F G).obj a)).hom_inv, X.id_comp]
        rfl }
  counit :=
    { app := fun a => catIsoSymm (liftIsoInHEq L a)
      naturality := fun {a b} u => by
        apply homotopyEqHom_ext
        change X.comp (X.comp (L.liftIso a).inv (X.comp u.hom (L.liftIso b).hom)) (L.liftIso b).inv =
          X.comp (L.liftIso a).inv u.hom
        rw [X.comp_assoc, X.comp_assoc, (L.liftIso b).hom_inv, X.comp_id] }

private def equivToLifting {X Y : SmallCat} {F G : CatFunctor X Y}
    (E : IsCatEquiv (eqToHomotopyEq F G)) : ClovenEqIsoLifting F G where
  liftObj := fun a => E.inv.obj a
  liftIso := fun a =>
    let e := catIsoSymm (E.counit.app a)
    { hom := e.hom.hom
      inv := e.inv.hom
      hom_inv := congrArg HomotopyEqHom.hom e.hom_inv
      inv_hom := congrArg HomotopyEqHom.hom e.inv_hom }
  liftComm := fun a => (catIsoSymm (E.counit.app a)).hom.comm

private theorem prove_exact_criterion : ExactCriterion := by
  intro X Y F G
  constructor
  · rintro ⟨E⟩; exact ⟨equivToLifting E⟩
  · rintro ⟨L⟩; exact ⟨liftingToEquiv L⟩

/-! ## Part 2: Pairing Fibration Criterion -/

private theorem eq_comp_of_prod_lift {Y : SmallCat} {y0 y1 y2 y3 : Y.Obj}
    {f : Y.Hom y0 y1} {g : Y.Hom y2 y3} {α : Y.Hom y0 y2}
    (h1 : y1 = y2) (h2 : y3 = y2)
    (hf : Y.comp f (eqToIso h1).hom = α)
    (hg : Y.comp g (eqToIso h2).hom = Y.id y2) :
    Y.comp f (eqToIso (h1.trans h2.symm)).hom = Y.comp α g := by
  cases h1; cases h2
  dsimp [eqToIso, catIsoRefl] at hf hg ⊢
  rw [Y.comp_id] at hf hg ⊢
  rw [hf, hg, Y.comp_id]

private def pairingFibrationToLifting {X Y : SmallCat} {F G : CatFunctor X Y}
    (P : ClovenIsofibration (pairFunctor F G)) : ClovenEqIsoLifting F G :=
  let tgt (a : HomotopyEqObj F G) : (prodCat Y Y).Obj := (G.obj a.val, G.obj a.val)
  let αProd (a : HomotopyEqObj F G) :
      CatIso (prodCat Y Y) ((pairFunctor F G).obj a.val) (tgt a) :=
    { hom := (a.iso.hom, Y.id (G.obj a.val))
      inv := (a.iso.inv, Y.id (G.obj a.val))
      hom_inv := Prod.ext a.iso.hom_inv (Y.id_comp (Y.id (G.obj a.val)))
      inv_hom := Prod.ext a.iso.inv_hom (Y.id_comp (Y.id (G.obj a.val))) }
  { liftObj := fun a =>
      let x' := P.liftObj a.val (tgt a) (αProd a)
      let hx' := P.liftObj_eq a.val (tgt a) (αProd a)
      ⟨x', (congrArg Prod.fst hx').trans (congrArg Prod.snd hx').symm⟩
    liftIso := fun a => P.liftIso a.val (tgt a) (αProd a)
    liftComm := fun a => by
      let hx' := P.liftObj_eq a.val (tgt a) (αProd a)
      let hmap := P.liftIso_map a.val (tgt a) (αProd a)
      let φ := P.liftIso a.val (tgt a) (αProd a)
      have hF : Y.comp (F.map φ.hom) (eqToIso (congrArg Prod.fst hx')).hom = a.iso.hom := by
        have h1 := congrArg Prod.fst hmap
        rw [← eqToIso_prod_fst hx']
        exact h1
      have hG : Y.comp (G.map φ.hom) (eqToIso (congrArg Prod.snd hx')).hom = Y.id (G.obj a.val) := by
        have h2 := congrArg Prod.snd hmap
        rw [← eqToIso_prod_snd hx']
        exact h2
      exact eq_comp_of_prod_lift (congrArg Prod.fst hx') (congrArg Prod.snd hx') hF hG }

private theorem prove_pairing_fibration_criterion : PairingFibrationCriterion := by
  intro X Y F G ⟨P⟩
  exact ⟨liftingToEquiv (pairingFibrationToLifting P)⟩

/-! ## Part 3: Pullback-as-Equalizer One-Fibration Criterion + Strict Separation -/

private theorem comp_map_id_right {W Y : SmallCat} (l : CatFunctor W Y)
    {y : Y.Obj} {w : W.Obj} (α : Y.Hom y (l.obj w)) :
    α = Y.comp α (l.map (W.id w)) := by
  rw [l.map_id, Y.comp_id]

private def oneFibrationToLifting {Z W Y : SmallCat} (k : CatFunctor Z Y) (l : CatFunctor W Y)
    (P : ClovenIsofibration k) :
    ClovenEqIsoLifting (compFunctor (fstFunctor Z W) k) (compFunctor (sndFunctor Z W) l) where
  liftObj := fun a =>
    ⟨(P.liftObj a.val.1 (l.obj a.val.2) a.iso, a.val.2),
      P.liftObj_eq a.val.1 (l.obj a.val.2) a.iso⟩
  liftIso := fun a =>
    { hom := ((P.liftIso a.val.1 (l.obj a.val.2) a.iso).hom, W.id a.val.2)
      inv := ((P.liftIso a.val.1 (l.obj a.val.2) a.iso).inv, W.id a.val.2)
      hom_inv := Prod.ext (P.liftIso a.val.1 (l.obj a.val.2) a.iso).hom_inv (W.id_comp (W.id a.val.2))
      inv_hom := Prod.ext (P.liftIso a.val.1 (l.obj a.val.2) a.iso).inv_hom (W.id_comp (W.id a.val.2)) }
  liftComm := fun a =>
    (P.liftIso_map a.val.1 (l.obj a.val.2) a.iso).trans (comp_map_id_right l a.iso.hom)

private def idIsofibration (C : SmallCat) : ClovenIsofibration (idFunctor C) where
  liftObj := fun _ b _ => b
  liftObj_eq := fun _ _ _ => rfl
  liftIso := fun _ _ α => α
  liftIso_map := fun _ _ α => C.comp_id α.hom

private theorem falsePoint_not_isofibration : IsEmpty (ClovenIsofibration falsePoint) := by
  refine ⟨fun P => ?_⟩
  let α : CatIso walkingIsoCat false true := ⟨(), (), rfl, rfl⟩
  have h := P.liftObj_eq () true α
  exact Bool.noConfusion h

private theorem prodMap_id_falsePoint_not_isofibration :
    IsEmpty (ClovenIsofibration (prodMapFunctor (idFunctor walkingIsoCat) falsePoint)) := by
  refine ⟨fun P => ?_⟩
  let α : CatIso (prodCat walkingIsoCat walkingIsoCat) (false, false) (false, true) :=
    ⟨((), ()), ((), ()), rfl, rfl⟩
  have h := congrArg Prod.snd (P.liftObj_eq (false, ()) (false, true) α)
  exact Bool.noConfusion h

private theorem prove_pullback_one_fibration : PullbackOneFibrationTheorem := by
  constructor
  · intro Z W Y k l ⟨P⟩
    exact ⟨liftingToEquiv (oneFibrationToLifting k l P)⟩
  · refine ⟨walkingIsoCat, unitCat, walkingIsoCat, idFunctor walkingIsoCat, falsePoint,
      ⟨idIsofibration walkingIsoCat⟩, prodMap_id_falsePoint_not_isofibration, ?_⟩
    exact ⟨liftingToEquiv (oneFibrationToLifting (idFunctor walkingIsoCat) falsePoint
      (idIsofibration walkingIsoCat))⟩

/-! ## Part 4: MO Answer Counterexample (Walking Isomorphism I, F = Id, G = swap) -/

private def idCatIso (C : SmallCat) : IsCatIso (idFunctor C) where
  inv := idFunctor C
  left_inv_obj := fun _ => rfl
  right_inv_obj := fun _ => rfl
  left_inv_hom := fun f => by dsimp [idFunctor, eqToIso, catIsoRefl]; rw [C.comp_id, C.id_comp]
  right_inv_hom := fun g => by dsimp [idFunctor, eqToIso, catIsoRefl]; rw [C.comp_id, C.id_comp]

private def swapCatIso : IsCatIso swapWalkingIso where
  inv := swapWalkingIso
  left_inv_obj := fun b => by cases b <;> rfl
  right_inv_obj := fun b => by cases b <;> rfl
  left_inv_hom := fun _ => rfl
  right_inv_hom := fun _ => rfl

private def swapIsofibration : ClovenIsofibration swapWalkingIso where
  liftObj := fun _ b _ => Bool.not b
  liftObj_eq := fun _ b _ => by cases b <;> rfl
  liftIso := fun _ _ _ => ⟨(), (), rfl, rfl⟩
  liftIso_map := fun _ _ _ => rfl

private theorem prove_both_acyclic_fibrations_counterexample :
    BothAcyclicFibrationsCounterexample := by
  refine ⟨⟨idCatIso walkingIsoCat⟩, ⟨swapCatIso⟩,
    ⟨idIsofibration walkingIsoCat⟩, ⟨swapIsofibration⟩, ?_, ?_, ?_⟩
  · -- hEq(Id_I, swap_I) is equivalent to the terminal category 1
    let F := idFunctor walkingIsoCat
    let G := swapWalkingIso
    let toUnit : CatFunctor (homotopyEqCat F G) unitCat :=
      { obj := fun _ => ()
        map := fun _ => ()
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    let baseObj : HomotopyEqObj F G := ⟨false, ⟨(), (), rfl, rfl⟩⟩
    let fromUnit : CatFunctor unitCat (homotopyEqCat F G) :=
      { obj := fun _ => baseObj
        map := fun _ => ⟨(), rfl⟩
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    refine ⟨toUnit, ⟨{
      inv := fromUnit
      unit :=
        { app := fun _ =>
            { hom := ⟨(), rfl⟩
              inv := ⟨(), rfl⟩
              hom_inv := rfl
              inv_hom := rfl }
          naturality := fun _ => rfl }
      counit :=
        { app := fun _ => ⟨(), (), rfl, rfl⟩
          naturality := fun _ => rfl } }⟩⟩
  · -- Strict equalizer Eq(Id_I, swap_I) is empty
    refine ⟨fun a => ?_⟩
    cases h : a.val with
    | false =>
      have heq := a.eq
      rw [h] at heq
      exact Bool.noConfusion heq
    | true =>
      have heq := a.eq
      rw [h] at heq
      exact Bool.noConfusion heq
  · -- Canonical comparison iota : Eq(Id_I, swap_I) -> hEq(Id_I, swap_I) is NOT an equivalence
    refine ⟨fun E => ?_⟩
    let baseObj : HomotopyEqObj (idFunctor walkingIsoCat) swapWalkingIso :=
      ⟨false, ⟨(), (), rfl, rfl⟩⟩
    let a := E.inv.obj baseObj
    cases h : a.val with
    | false =>
      have heq := a.eq
      rw [h] at heq
      exact Bool.noConfusion heq
    | true =>
      have heq := a.eq
      rw [h] at heq
      exact Bool.noConfusion heq

/-! ## Part 5: Neither-Fibration Positive Witness (F = G = falsePoint : 1 -> I) -/

private def falsePointPairLifting : ClovenEqIsoLifting falsePoint falsePoint where
  liftObj := fun _ => ⟨(), rfl⟩
  liftIso := fun _ => ⟨(), (), rfl, rfl⟩
  liftComm := fun _ => rfl

private theorem prove_neither_fibration_positive : NeitherFibrationPositiveWitness :=
  ⟨unitCat, walkingIsoCat, falsePoint, falsePoint,
   falsePoint_not_isofibration, falsePoint_not_isofibration,
   ⟨liftingToEquiv falsePointPairLifting⟩⟩

end OMA.P_mo_242915

theorem OMA.solution : type_of% @OMA.S_mo_242915.main :=
  ⟨OMA.P_mo_242915.prove_exact_criterion,
   OMA.P_mo_242915.prove_pairing_fibration_criterion,
   OMA.P_mo_242915.prove_pullback_one_fibration,
   OMA.P_mo_242915.prove_both_acyclic_fibrations_counterexample,
   OMA.P_mo_242915.prove_neither_fibration_positive⟩
