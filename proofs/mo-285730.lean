import OMAStatements.S_mo_285730

namespace OMA.P_mo_285730

open OMA.S_mo_285730

/-! ### Basic `eqToHom` and `CatIso` utilities -/

private theorem eqToHom_refl {C : SmallCat} (X : C.Obj) :
    eqToHom (rfl : X = X) = C.id X := rfl

private theorem eqToHom_trans {C : SmallCat} {X Y Z : C.Obj} (h1 : X = Y) (h2 : Y = Z) :
    C.comp (eqToHom h1) (eqToHom h2) = eqToHom (h1.trans h2) := by
  subst h1; subst h2; exact C.id_comp _

private theorem eqToHom_symm_comp {C : SmallCat} {X Y : C.Obj} (h : X = Y) :
    C.comp (eqToHom h) (eqToHom h.symm) = C.id X := by
  subst h; exact C.id_comp _

private theorem eqToHom_comp_symm {C : SmallCat} {X Y : C.Obj} (h : X = Y) :
    C.comp (eqToHom h.symm) (eqToHom h) = C.id Y := by
  subst h; exact C.id_comp _

private theorem actL_eqToHom_left {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    {A1 A2 : CS.Obj} (h : A1 = A2) (m : MS.Obj) :
    M.actLHom (eqToHom h) (MS.id m) = eqToHom (congrArg (fun A => M.actL A m) h) := by
  subst h; exact M.actL_id _ _

private theorem actR_eqToHom_right {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (m : MS.Obj) {A1 A2 : CS.Obj} (h : A1 = A2) :
    M.actRHom (MS.id m) (eqToHom h) = eqToHom (congrArg (M.actR m) h) := by
  subst h; exact M.actR_id _ _

private theorem actL_eqToHom_right {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (A : CS.Obj) {m1 m2 : MS.Obj} (h : m1 = m2) :
    M.actLHom (CS.id A) (eqToHom h) = eqToHom (congrArg (M.actL A) h) := by
  subst h; exact M.actL_id _ _

private theorem actR_eqToHom_left {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    {m1 m2 : MS.Obj} (h : m1 = m2) (A : CS.Obj) :
    M.actRHom (eqToHom h) (CS.id A) = eqToHom (congrArg (fun m => M.actR m A) h) := by
  subst h; exact M.actR_id _ _

private theorem tensor_eqToHom_right {CS : SmallCat} (C : StrictMonOn CS)
    (A : CS.Obj) {B1 B2 : CS.Obj} (h : B1 = B2) :
    C.tensorHom (CS.id A) (eqToHom h) = eqToHom (congrArg (C.tensorObj A) h) := by
  subst h; exact C.tensor_id _ _

private theorem tensor_eqToHom_left {CS : SmallCat} (C : StrictMonOn CS)
    {A1 A2 : CS.Obj} (h : A1 = A2) (B : CS.Obj) :
    C.tensorHom (eqToHom h) (CS.id B) = eqToHom (congrArg (fun A => C.tensorObj A B) h) := by
  subst h; exact C.tensor_id _ _

private theorem map_prod_id {C1 C2 D : SmallCat} (F : Functor (prodCat C1 C2) D)
    (x1 : C1.Obj) (x2 : C2.Obj) :
    F.map ((C1.id x1, C2.id x2) : (prodCat C1 C2).Hom (x1, x2) (x1, x2)) =
      D.id (F.obj (x1, x2)) :=
  F.map_id (x1, x2)

private theorem inter_square {C : SmallCat} {A0 A1 A2 A3 A4 B1 B2 B3 : C.Obj}
    {f1 : C.Hom A0 A1} {f2 : C.Hom A1 A2} {f3 : C.Hom A2 A3} {f4 : C.Hom A3 A4}
    {g1 : C.Hom A0 B1} {g2 : C.Hom B1 A2} {g3 : C.Hom A2 B3} {g4 : C.Hom B3 A4}
    {k2 : C.Hom B1 B2} {k3 : C.Hom B2 B3}
    (h1 : C.comp f1 f2 = C.comp g1 g2)
    (h2 : C.comp g3 g4 = C.comp f3 f4)
    (hs : C.comp g2 g3 = C.comp k2 k3) :
    C.comp f1 (C.comp f2 (C.comp f3 f4)) = C.comp g1 (C.comp k2 (C.comp k3 g4)) := by
  rw [← C.comp_assoc, h1, ← h2, C.comp_assoc, ← C.comp_assoc g2, hs, C.comp_assoc]

private theorem comp5_nat {C : SmallCat} {X0 X1 X2 X3 X4 X5 Y0 Y1 Y2 Y3 Y4 Y5 : C.Obj}
    {u0 : C.Hom X0 Y0} {u1 : C.Hom X1 Y1} {u2 : C.Hom X2 Y2}
    {u3 : C.Hom X3 Y3} {u4 : C.Hom X4 Y4} {u5 : C.Hom X5 Y5}
    {a1 : C.Hom X0 X1} {a2 : C.Hom X1 X2} {a3 : C.Hom X2 X3} {a4 : C.Hom X3 X4} {a5 : C.Hom X4 X5}
    {b1 : C.Hom Y0 Y1} {b2 : C.Hom Y1 Y2} {b3 : C.Hom Y2 Y3} {b4 : C.Hom Y3 Y4} {b5 : C.Hom Y4 Y5}
    (h1 : C.comp u0 b1 = C.comp a1 u1)
    (h2 : C.comp u1 b2 = C.comp a2 u2)
    (h3 : C.comp u2 b3 = C.comp a3 u3)
    (h4 : C.comp u3 b4 = C.comp a4 u4)
    (h5 : C.comp u4 b5 = C.comp a5 u5) :
    C.comp u0 (C.comp b1 (C.comp b2 (C.comp b3 (C.comp b4 b5)))) =
      C.comp (C.comp a1 (C.comp a2 (C.comp a3 (C.comp a4 a5)))) u5 := by
  rw [← C.comp_assoc, h1, C.comp_assoc, ← C.comp_assoc u1, h2, C.comp_assoc,
      ← C.comp_assoc u2, h3, C.comp_assoc, ← C.comp_assoc u3, h4, C.comp_assoc, h5]
  simp only [C.comp_assoc]

private theorem eqToHom_self {C : SmallCat} {X : C.Obj} (h : X = X) :
    eqToHom h = C.id X := rfl

private theorem eqToHom_comp_assoc {C : SmallCat} {W X Y Z : C.Obj}
    (h1 : W = X) (h2 : X = Y) (f : C.Hom Y Z) :
    C.comp (eqToHom h1) (C.comp (eqToHom h2) f) = C.comp (eqToHom (h1.trans h2)) f := by
  rw [← C.comp_assoc, eqToHom_trans]

private theorem map_prod_comp {C1 C2 D : SmallCat} (F : Functor (prodCat C1 C2) D)
    {x1 y1 z1 : C1.Obj} {x2 y2 z2 : C2.Obj}
    (f1 : C1.Hom x1 y1) (g1 : C1.Hom y1 z1) (f2 : C2.Hom x2 y2) (g2 : C2.Hom y2 z2) :
    F.map ((C1.comp f1 g1, C2.comp f2 g2) : (prodCat C1 C2).Hom (x1, x2) (z1, z2)) =
      D.comp (F.map ((f1, f2) : (prodCat C1 C2).Hom (x1, x2) (y1, y2)))
        (F.map ((g1, g2) : (prodCat C1 C2).Hom (y1, y2) (z1, z2))) :=
  F.map_comp ((f1, f2) : (prodCat C1 C2).Hom (x1, x2) (y1, y2))
    ((g1, g2) : (prodCat C1 C2).Hom (y1, y2) (z1, z2))

private theorem map_eqToHom_left {C1 C2 D : SmallCat} (F : Functor (prodCat C1 C2) D)
    {x1 y1 : C1.Obj} (h1 : x1 = y1) (x2 : C2.Obj) :
    F.map (X := (x1, x2)) (Y := (y1, x2)) (eqToHom h1, C2.id x2) =
      eqToHom (congrArg (fun a => F.obj (a, x2)) h1) := by
  subst h1; exact F.map_id (x1, x2)

private theorem map_eqToHom_right {C1 C2 D : SmallCat} (F : Functor (prodCat C1 C2) D)
    (x1 : C1.Obj) {x2 y2 : C2.Obj} (h2 : x2 = y2) :
    F.map (X := (x1, x2)) (Y := (x1, y2)) (C1.id x1, eqToHom h2) =
      eqToHom (congrArg (fun b => F.obj (x1, b)) h2) := by
  subst h2; exact F.map_id (x1, x2)

private theorem comp_cancel_left_eqToHom {C : SmallCat} {X Y Z : C.Obj}
    (h : X = Y) {f g : C.Hom Y Z}
    (heq : C.comp (eqToHom h) f = C.comp (eqToHom h) g) : f = g := by
  subst h
  rw [eqToHom_refl, C.id_comp, C.id_comp] at heq
  exact heq

private theorem comp_cancel_right_eqToHom {C : SmallCat} {X Y Z : C.Obj}
    (h : Y = Z) {f g : C.Hom X Y}
    (heq : C.comp f (eqToHom h) = C.comp g (eqToHom h)) : f = g := by
  subst h
  rw [eqToHom_refl, C.comp_id, C.comp_id] at heq
  exact heq

private theorem eqToHom_conj_move {C : SmallCat} {X1 X2 Y1 Y2 : C.Obj}
    (hX : X1 = X2) (hY : Y1 = Y2) {f : C.Hom X1 Y1} {g : C.Hom X2 Y2}
    (h : C.comp f (eqToHom hY) = C.comp (eqToHom hX) g) :
    C.comp (eqToHom hX.symm) f = C.comp g (eqToHom hY.symm) := by
  apply comp_cancel_left_eqToHom hX
  apply comp_cancel_right_eqToHom hY
  rw [← C.comp_assoc, ← C.comp_assoc, eqToHom_symm_comp, C.id_comp,
      C.comp_assoc, C.comp_assoc, eqToHom_comp_symm, C.comp_id]
  exact h

private theorem actLHom_assoc_symm {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    {A1 A2 B1 B2 : CS.Obj} {m1 m2 : MS.Obj}
    (f1 : CS.Hom A1 A2) (f2 : CS.Hom B1 B2) (g : MS.Hom m1 m2) :
    MS.comp (M.actLHom f1 (M.actLHom f2 g)) (eqToHom (M.actL_assoc A2 B2 m2).symm) =
      MS.comp (eqToHom (M.actL_assoc A1 B1 m1).symm) (M.actLHom (C.tensorHom f1 f2) g) :=
  (eqToHom_conj_move (M.actL_assoc A1 B1 m1) (M.actL_assoc A2 B2 m2)
    (M.actLHom_assoc f1 f2 g)).symm

private theorem actRHom_assoc_symm {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    {m1 m2 : MS.Obj} {A1 A2 B1 B2 : CS.Obj}
    (g : MS.Hom m1 m2) (f1 : CS.Hom A1 A2) (f2 : CS.Hom B1 B2) :
    MS.comp (M.actRHom (M.actRHom g f1) f2) (eqToHom (M.actR_assoc m2 A2 B2).symm) =
      MS.comp (eqToHom (M.actR_assoc m1 A1 B1).symm) (M.actRHom g (C.tensorHom f1 f2)) :=
  (eqToHom_conj_move (M.actR_assoc m1 A1 B1) (M.actR_assoc m2 A2 B2)
    (M.actRHom_assoc g f1 f2)).symm

private theorem act_mid_hom_symm {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    {A1 A2 B1 B2 : CS.Obj} {m1 m2 : MS.Obj}
    (f1 : CS.Hom A1 A2) (g : MS.Hom m1 m2) (f2 : CS.Hom B1 B2) :
    MS.comp (M.actLHom f1 (M.actRHom g f2)) (eqToHom (M.act_mid A2 m2 B2).symm) =
      MS.comp (eqToHom (M.act_mid A1 m1 B1).symm) (M.actRHom (M.actLHom f1 g) f2) :=
  (eqToHom_conj_move (M.act_mid A1 m1 B1) (M.act_mid A2 m2 B2)
    (M.act_mid_hom f1 g f2)).symm

private def isoEqToHom {C : SmallCat} {X Y : C.Obj} (h : X = Y) : CatIso C X Y where
  hom := eqToHom h
  inv := eqToHom h.symm
  hom_inv := eqToHom_symm_comp h
  inv_hom := eqToHom_comp_symm h

private def isoComp {C : SmallCat} {X Y Z : C.Obj}
    (i1 : CatIso C X Y) (i2 : CatIso C Y Z) : CatIso C X Z where
  hom := C.comp i1.hom i2.hom
  inv := C.comp i2.inv i1.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc i2.hom, i2.hom_inv, C.id_comp, i1.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc i1.inv, i1.inv_hom, C.id_comp, i2.inv_hom]

private def isoActL {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    {A1 A2 : CS.Obj} {M1 M2 : MS.Obj}
    (iA : CatIso CS A1 A2) (iM : CatIso MS M1 M2) :
    CatIso MS (M.actL A1 M1) (M.actL A2 M2) where
  hom := M.actLHom iA.hom iM.hom
  inv := M.actLHom iA.inv iM.inv
  hom_inv := by rw [← M.actL_comp, iA.hom_inv, iM.hom_inv, M.actL_id]
  inv_hom := by rw [← M.actL_comp, iA.inv_hom, iM.inv_hom, M.actL_id]

private def isoActR {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    {M1 M2 : MS.Obj} {A1 A2 : CS.Obj}
    (iM : CatIso MS M1 M2) (iA : CatIso CS A1 A2) :
    CatIso MS (M.actR M1 A1) (M.actR M2 A2) where
  hom := M.actRHom iM.hom iA.hom
  inv := M.actRHom iM.inv iA.inv
  hom_inv := by rw [← M.actR_comp, iM.hom_inv, iA.hom_inv, M.actR_id]
  inv_hom := by rw [← M.actR_comp, iM.inv_hom, iA.inv_hom, M.actR_id]

private def isoId (C : SmallCat) (X : C.Obj) : CatIso C X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp _
  inv_hom := C.id_comp _

private def isoMap {C D : SmallCat} (F : Functor C D) {X Y : C.Obj} (i : CatIso C X Y) :
    CatIso D (F.obj X) (F.obj Y) where
  hom := F.map i.hom
  inv := F.map i.inv
  hom_inv := by rw [← F.map_comp, i.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, i.inv_hom, F.map_id]

private def isoProd {C D : SmallCat} {X1 Y1 : C.Obj} {X2 Y2 : D.Obj}
    (i1 : CatIso C X1 Y1) (i2 : CatIso D X2 Y2) :
    CatIso (prodCat C D) (X1, X2) (Y1, Y2) where
  hom := (i1.hom, i2.hom)
  inv := (i1.inv, i2.inv)
  hom_inv := Prod.ext i1.hom_inv i2.hom_inv
  inv_hom := Prod.ext i1.inv_hom i2.inv_hom

private theorem catIso_ext {C : SmallCat} {X Y : C.Obj} {i1 i2 : CatIso C X Y}
    (h : i1.hom = i2.hom) : i1 = i2 := by
  cases i1 with
  | mk h1 v1 hv1 vh1 =>
    cases i2 with
    | mk h2 v2 hv2 vh2 =>
      dsimp only at h
      subst h
      have hv : v1 = v2 := by
        calc
          v1 = C.comp v1 (C.id X) := (C.comp_id v1).symm
          _ = C.comp v1 (C.comp h1 v2) := by rw [hv2]
          _ = C.comp (C.comp v1 h1) v2 := (C.comp_assoc v1 h1 v2).symm
          _ = C.comp (C.id Y) v2 := by rw [vh1]
          _ = v2 := C.id_comp v2
      subst hv
      rfl

private theorem relCenterHom_ext {CS MS : SmallCat} {C : StrictMonOn CS} {M : BimodOn C MS}
    {X Y : RelCenterObj M} {f g : RelCenterHom X Y} (h : f.mor = g.mor) : f = g := by
  cases f with
  | mk fm fc =>
    cases g with
    | mk gm gc =>
      dsimp only at h
      subst h
      rfl

private theorem relCenterObj_ext {CS MS : SmallCat} {C : StrictMonOn CS} {M : BimodOn C MS}
    {X Y : RelCenterObj M} (hobj : X.obj = Y.obj)
    (hbraid : ∀ A : CS.Obj,
      MS.comp (X.braid.iso A).hom (eqToHom (congrArg (fun m => M.actR m A) hobj)) =
        MS.comp (eqToHom (congrArg (M.actL A) hobj)) (Y.braid.iso A).hom) :
    X = Y := by
  cases X with
  | mk Xo Xb =>
    cases Y with
    | mk Yo Yb =>
      dsimp only at hobj hbraid
      subst hobj
      cases Xb with
      | mk Xi Xn Xu Xh =>
        cases Yb with
        | mk Yi Yn Yu Yh =>
          have hi : Xi = Yi := by
            funext A
            apply catIso_ext
            have hA := hbraid A
            dsimp only [eqToHom] at hA
            rw [MS.comp_id, MS.id_comp] at hA
            exact hA
          subst hi
          rfl

private theorem eqToHom_relCenter {CS MS : SmallCat} {C : StrictMonOn CS} {M : BimodOn C MS}
    {X Y : (relCenterCat M).Obj} (h : X = Y) :
    (eqToHom (C := relCenterCat M) h).mor = eqToHom (congrArg RelCenterObj.obj h) := by
  subst h; rfl

/-! ### Normalized accessors for `RelCenterObj (regBimod C)` -/

private def zIso {CS : SmallCat} {C : StrictMonOn CS}
    (X : RelCenterObj (regBimod C)) (A : CS.Obj) :
    CatIso CS (C.tensorObj A X.obj) (C.tensorObj X.obj A) :=
  X.braid.iso A

private theorem zIso_nat {CS : SmallCat} {C : StrictMonOn CS}
    (X : RelCenterObj (regBimod C)) {A B : CS.Obj} (f : CS.Hom A B) :
    CS.comp (C.tensorHom f (CS.id X.obj)) (zIso X B).hom =
      CS.comp (zIso X A).hom (C.tensorHom (CS.id X.obj) f) :=
  X.braid.naturality f

private theorem zIso_unit {CS : SmallCat} {C : StrictMonOn CS}
    (X : RelCenterObj (regBimod C)) :
    CS.comp (zIso X C.unit).hom (eqToHom (C.unit_right X.obj)) = eqToHom (C.unit_left X.obj) :=
  X.braid.unit_eq

private theorem zIso_hex {CS : SmallCat} {C : StrictMonOn CS}
    (X : RelCenterObj (regBimod C)) (A B : CS.Obj) :
    CS.comp (zIso X (C.tensorObj A B)).hom (eqToHom (C.tensor_assoc X.obj A B).symm) =
      CS.comp (eqToHom (C.tensor_assoc A B X.obj))
        (CS.comp (C.tensorHom (CS.id A) (zIso X B).hom)
          (CS.comp (eqToHom (C.tensor_assoc A X.obj B).symm)
            (C.tensorHom (zIso X A).hom (CS.id B)))) :=
  X.braid.hexagon A B

private theorem zHom_comm {CS : SmallCat} {C : StrictMonOn CS}
    {X Y : RelCenterObj (regBimod C)} (f : RelCenterHom X Y) (A : CS.Obj) :
    CS.comp (C.tensorHom (CS.id A) f.mor) (zIso Y A).hom =
      CS.comp (zIso X A).hom (C.tensorHom f.mor (CS.id A)) :=
  f.comm A

/-! ### Unit object in `Z(C)` -/

private def zcUnit {CS : SmallCat} (C : StrictMonOn CS) : RelCenterObj (regBimod C) where
  obj := C.unit
  braid :=
    { iso := fun A => isoEqToHom ((C.unit_right A).trans (C.unit_left A).symm)
      naturality := fun {A B} f => by
        dsimp only [regBimod, isoEqToHom]
        have hR := C.tensorHom_unit_right f
        have hL := C.tensorHom_unit_left f
        apply comp_cancel_right_eqToHom (C.unit_left B)
        have h1 : CS.comp (eqToHom ((C.unit_right A).trans (C.unit_left A).symm))
            (eqToHom (C.unit_left A)) = eqToHom (C.unit_right A) := by
          rw [eqToHom_trans]
        calc
          CS.comp (CS.comp (C.tensorHom f (CS.id C.unit))
              (eqToHom ((C.unit_right B).trans (C.unit_left B).symm)))
              (eqToHom (C.unit_left B))
              = CS.comp (C.tensorHom f (CS.id C.unit)) (eqToHom (C.unit_right B)) := by
                rw [CS.comp_assoc, eqToHom_trans]
          _ = CS.comp (eqToHom (C.unit_right A)) f := hR
          _ = CS.comp (CS.comp (eqToHom ((C.unit_right A).trans (C.unit_left A).symm))
                (eqToHom (C.unit_left A))) f := by rw [h1]
          _ = CS.comp (eqToHom ((C.unit_right A).trans (C.unit_left A).symm))
                (CS.comp (eqToHom (C.unit_left A)) f) := CS.comp_assoc _ _ _
          _ = CS.comp (eqToHom ((C.unit_right A).trans (C.unit_left A).symm))
                (CS.comp (C.tensorHom (CS.id C.unit) f) (eqToHom (C.unit_left B))) := by rw [← hL]
          _ = CS.comp (CS.comp (eqToHom ((C.unit_right A).trans (C.unit_left A).symm))
                (C.tensorHom (CS.id C.unit) f)) (eqToHom (C.unit_left B)) := (CS.comp_assoc _ _ _).symm
      unit_eq := by
        change CS.comp (eqToHom ((C.unit_right C.unit).trans (C.unit_left C.unit).symm))
            (eqToHom (C.unit_right C.unit)) = eqToHom (C.unit_left C.unit)
        rw [eqToHom_trans]
      hexagon := fun A B => by
        change CS.comp (eqToHom ((C.unit_right (C.tensorObj A B)).trans (C.unit_left (C.tensorObj A B)).symm))
            (eqToHom (C.tensor_assoc C.unit A B).symm) =
          CS.comp (eqToHom (C.tensor_assoc A B C.unit))
            (CS.comp (C.tensorHom (CS.id A) (eqToHom ((C.unit_right B).trans (C.unit_left B).symm)))
              (CS.comp (eqToHom (C.tensor_assoc A C.unit B).symm)
                (C.tensorHom (eqToHom ((C.unit_right A).trans (C.unit_left A).symm)) (CS.id B))))
        rw [eqToHom_trans, tensor_eqToHom_right, tensor_eqToHom_left,
            eqToHom_trans, eqToHom_trans, eqToHom_trans] }

/-! ### Left action `X ▷ m` of `Z(C)` on `Z_C(M)` -/

private def actLIso {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (X : RelCenterObj (regBimod C)) (m : RelCenterObj M) (A : CS.Obj) :
    CatIso MS (M.actL A (M.actL X.obj m.obj)) (M.actR (M.actL X.obj m.obj) A) :=
  isoComp (isoEqToHom (M.actL_assoc A X.obj m.obj).symm)
    (isoComp (isoActL M (zIso X A) (isoId MS m.obj))
      (isoComp (isoEqToHom (M.actL_assoc X.obj A m.obj))
        (isoComp (isoActL M (isoId CS X.obj) (m.braid.iso A))
          (isoEqToHom (M.act_mid X.obj m.obj A).symm))))

private theorem actL_naturality {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (X : RelCenterObj (regBimod C)) (m : RelCenterObj M) {A B : CS.Obj} (f : CS.Hom A B) :
    MS.comp (M.actLHom f (MS.id (M.actL X.obj m.obj))) (actLIso M X m B).hom =
      MS.comp (actLIso M X m A).hom (M.actRHom (MS.id (M.actL X.obj m.obj)) f) := by
  dsimp only [actLIso, isoComp, isoEqToHom, isoActL, isoId]
  have h1 : MS.comp (M.actLHom f (MS.id (M.actL X.obj m.obj)))
      (eqToHom (M.actL_assoc B X.obj m.obj).symm) =
      MS.comp (eqToHom (M.actL_assoc A X.obj m.obj).symm)
        (M.actLHom (C.tensorHom f (CS.id X.obj)) (MS.id m.obj)) := by
    have ha := actLHom_assoc_symm M f (CS.id X.obj) (MS.id m.obj)
    rw [M.actL_id] at ha
    exact ha
  have h2 : MS.comp (M.actLHom (C.tensorHom f (CS.id X.obj)) (MS.id m.obj))
      (M.actLHom (zIso X B).hom (MS.id m.obj)) =
      MS.comp (M.actLHom (zIso X A).hom (MS.id m.obj))
        (M.actLHom (C.tensorHom (CS.id X.obj) f) (MS.id m.obj)) := by
    rw [← M.actL_comp, ← M.actL_comp, MS.id_comp]
    congr 1
    exact zIso_nat X f
  have h3 := M.actLHom_assoc (CS.id X.obj) f (MS.id m.obj)
  have h4 : MS.comp (M.actLHom (CS.id X.obj) (M.actLHom f (MS.id m.obj)))
      (M.actLHom (CS.id X.obj) (m.braid.iso B).hom) =
      MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso A).hom)
        (M.actLHom (CS.id X.obj) (M.actRHom (MS.id m.obj) f)) := by
    rw [← M.actL_comp, ← M.actL_comp, CS.id_comp]
    congr 1
    exact m.braid.naturality f
  have h5 : MS.comp (M.actLHom (CS.id X.obj) (M.actRHom (MS.id m.obj) f))
      (eqToHom (M.act_mid X.obj m.obj B).symm) =
      MS.comp (eqToHom (M.act_mid X.obj m.obj A).symm)
        (M.actRHom (MS.id (M.actL X.obj m.obj)) f) := by
    have hm := act_mid_hom_symm M (CS.id X.obj) (MS.id m.obj) f
    rw [M.actL_id] at hm
    exact hm
  calc
    MS.comp (M.actLHom f (MS.id (M.actL X.obj m.obj)))
        (MS.comp (eqToHom (M.actL_assoc B X.obj m.obj).symm)
          (MS.comp (M.actLHom (zIso X B).hom (MS.id m.obj))
            (MS.comp (eqToHom (M.actL_assoc X.obj B m.obj))
              (MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso B).hom)
                (eqToHom (M.act_mid X.obj m.obj B).symm)))))
        = MS.comp (MS.comp (M.actLHom f (MS.id (M.actL X.obj m.obj)))
            (eqToHom (M.actL_assoc B X.obj m.obj).symm))
            (MS.comp (M.actLHom (zIso X B).hom (MS.id m.obj))
              (MS.comp (eqToHom (M.actL_assoc X.obj B m.obj))
                (MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso B).hom)
                  (eqToHom (M.act_mid X.obj m.obj B).symm)))) := (MS.comp_assoc _ _ _).symm
    _ = MS.comp (eqToHom (M.actL_assoc A X.obj m.obj).symm)
          (MS.comp (MS.comp (M.actLHom (C.tensorHom f (CS.id X.obj)) (MS.id m.obj))
              (M.actLHom (zIso X B).hom (MS.id m.obj)))
            (MS.comp (eqToHom (M.actL_assoc X.obj B m.obj))
              (MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso B).hom)
                (eqToHom (M.act_mid X.obj m.obj B).symm)))) := by
          rw [h1, MS.comp_assoc, MS.comp_assoc]
    _ = MS.comp (eqToHom (M.actL_assoc A X.obj m.obj).symm)
          (MS.comp (M.actLHom (zIso X A).hom (MS.id m.obj))
            (MS.comp (MS.comp (M.actLHom (C.tensorHom (CS.id X.obj) f) (MS.id m.obj))
                (eqToHom (M.actL_assoc X.obj B m.obj)))
              (MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso B).hom)
                (eqToHom (M.act_mid X.obj m.obj B).symm)))) := by
          rw [h2, MS.comp_assoc, MS.comp_assoc]
    _ = MS.comp (eqToHom (M.actL_assoc A X.obj m.obj).symm)
          (MS.comp (M.actLHom (zIso X A).hom (MS.id m.obj))
            (MS.comp (eqToHom (M.actL_assoc X.obj A m.obj))
              (MS.comp (MS.comp (M.actLHom (CS.id X.obj) (M.actLHom f (MS.id m.obj)))
                  (M.actLHom (CS.id X.obj) (m.braid.iso B).hom))
                (eqToHom (M.act_mid X.obj m.obj B).symm)))) := by
          rw [h3, MS.comp_assoc, MS.comp_assoc]
    _ = MS.comp (eqToHom (M.actL_assoc A X.obj m.obj).symm)
          (MS.comp (M.actLHom (zIso X A).hom (MS.id m.obj))
            (MS.comp (eqToHom (M.actL_assoc X.obj A m.obj))
              (MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso A).hom)
                (MS.comp (M.actLHom (CS.id X.obj) (M.actRHom (MS.id m.obj) f))
                  (eqToHom (M.act_mid X.obj m.obj B).symm))))) := by
          rw [h4, MS.comp_assoc]
    _ = MS.comp (MS.comp (eqToHom (M.actL_assoc A X.obj m.obj).symm)
          (MS.comp (M.actLHom (zIso X A).hom (MS.id m.obj))
            (MS.comp (eqToHom (M.actL_assoc X.obj A m.obj))
              (MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso A).hom)
                (eqToHom (M.act_mid X.obj m.obj A).symm)))))
          (M.actRHom (MS.id (M.actL X.obj m.obj)) f) := by
          rw [h5, MS.comp_assoc, MS.comp_assoc, MS.comp_assoc, MS.comp_assoc]

private theorem actL_unit_eq {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (X : RelCenterObj (regBimod C)) (m : RelCenterObj M) :
    MS.comp (actLIso M X m C.unit).hom (eqToHom (M.actR_unit (M.actL X.obj m.obj))) =
      eqToHom (M.actL_unit (M.actL X.obj m.obj)) := by
  dsimp only [actLIso, isoComp, isoEqToHom, isoActL, isoId]
  have hm_u : MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso C.unit).hom)
      (MS.comp (eqToHom (M.act_mid X.obj m.obj C.unit).symm)
        (eqToHom (M.actR_unit (M.actL X.obj m.obj)))) =
      eqToHom (congrArg (M.actL X.obj) (M.actL_unit m.obj)) := by
    rw [eqToHom_trans]
    have hmid : eqToHom ((M.act_mid X.obj m.obj C.unit).symm.trans (M.actR_unit (M.actL X.obj m.obj))) =
        M.actLHom (CS.id X.obj) (eqToHom (M.actR_unit m.obj)) := by
      rw [actL_eqToHom_right]
    rw [hmid, ← M.actL_comp, CS.id_comp, m.braid.unit_eq, actL_eqToHom_right]
  have hX_u : MS.comp (M.actLHom (zIso X C.unit).hom (MS.id m.obj))
      (MS.comp (eqToHom (M.actL_assoc X.obj C.unit m.obj))
        (eqToHom (congrArg (M.actL X.obj) (M.actL_unit m.obj)))) =
      eqToHom (congrArg (fun A => M.actL A m.obj) (C.unit_left X.obj)) := by
    rw [eqToHom_trans]
    have hR : eqToHom ((M.actL_assoc X.obj C.unit m.obj).trans
        (congrArg (M.actL X.obj) (M.actL_unit m.obj))) =
        M.actLHom (eqToHom (C.unit_right X.obj)) (MS.id m.obj) := by
      rw [actL_eqToHom_left]
    rw [hR, ← M.actL_comp, MS.id_comp, zIso_unit, actL_eqToHom_left]
  simp only [MS.comp_assoc]
  rw [hm_u, hX_u, eqToHom_trans]

private theorem actL_hexagon {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (X : RelCenterObj (regBimod C)) (m : RelCenterObj M) (A B : CS.Obj) :
    MS.comp (actLIso M X m (C.tensorObj A B)).hom (eqToHom (M.actR_assoc (M.actL X.obj m.obj) A B)) =
      MS.comp (eqToHom (M.actL_assoc A B (M.actL X.obj m.obj)))
        (MS.comp (M.actLHom (CS.id A) (actLIso M X m B).hom)
          (MS.comp (eqToHom (M.act_mid A (M.actL X.obj m.obj) B).symm)
            (M.actRHom (actLIso M X m A).hom (CS.id B)))) := by
  dsimp only [actLIso, isoComp, isoEqToHom, isoActL, isoId]
  have hXhex := zIso_hex X A B
  have hmhex := m.braid.hexagon A B
  have hL_id : ∀ {u v w : MS.Obj} (f : MS.Hom u v) (g : MS.Hom v w),
      M.actLHom (CS.id X.obj) (MS.comp f g) =
        MS.comp (M.actLHom (CS.id X.obj) f) (M.actLHom (CS.id X.obj) g) := by
    intro u v w f g; rw [← M.actL_comp, CS.id_comp]
  have hL_m : ∀ {u v w : CS.Obj} (f : CS.Hom u v) (g : CS.Hom v w),
      M.actLHom (CS.comp f g) (MS.id m.obj) =
        MS.comp (M.actLHom f (MS.id m.obj)) (M.actLHom g (MS.id m.obj)) := by
    intro u v w f g; rw [← M.actL_comp, MS.id_comp]
  have hR_m : MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso (C.tensorObj A B)).hom)
      (MS.comp (eqToHom (M.act_mid X.obj m.obj (C.tensorObj A B)).symm)
        (eqToHom (M.actR_assoc (M.actL X.obj m.obj) A B))) =
      MS.comp (eqToHom (congrArg (M.actL X.obj) (M.actL_assoc A B m.obj)))
        (MS.comp (M.actLHom (CS.id X.obj) (M.actLHom (CS.id A) (m.braid.iso B).hom))
          (MS.comp (eqToHom (congrArg (M.actL X.obj) (M.act_mid A m.obj B).symm))
            (MS.comp (M.actLHom (CS.id X.obj) (M.actRHom (m.braid.iso A).hom (CS.id B)))
              (eqToHom ((M.act_mid X.obj (M.actR m.obj A) B).symm.trans
                (congrArg (fun z => M.actR z B) (M.act_mid X.obj m.obj A).symm)))))) := by
    rw [eqToHom_trans]
    have hstep1 : eqToHom ((M.act_mid X.obj m.obj (C.tensorObj A B)).symm.trans
        (M.actR_assoc (M.actL X.obj m.obj) A B)) =
        MS.comp (M.actLHom (CS.id X.obj) (eqToHom (M.actR_assoc m.obj A B)))
          (eqToHom ((M.act_mid X.obj (M.actR m.obj A) B).symm.trans
            (congrArg (fun z => M.actR z B) (M.act_mid X.obj m.obj A).symm))) := by
      rw [actL_eqToHom_right, eqToHom_trans]
    rw [hstep1, ← MS.comp_assoc, ← hL_id, hmhex]
    simp only [hL_id, actL_eqToHom_right, MS.comp_assoc]
  have hX_step : MS.comp (M.actLHom (zIso X (C.tensorObj A B)).hom (MS.id m.obj))
      (MS.comp (eqToHom (M.actL_assoc X.obj (C.tensorObj A B) m.obj))
        (eqToHom (congrArg (M.actL X.obj) (M.actL_assoc A B m.obj)))) =
      MS.comp (eqToHom (congrArg (fun Z => M.actL Z m.obj) (C.tensor_assoc A B X.obj)))
        (MS.comp (M.actLHom (C.tensorHom (CS.id A) (zIso X B).hom) (MS.id m.obj))
          (MS.comp (eqToHom (congrArg (fun Z => M.actL Z m.obj) (C.tensor_assoc A X.obj B).symm))
            (MS.comp (M.actLHom (C.tensorHom (zIso X A).hom (CS.id B)) (MS.id m.obj))
              (eqToHom ((M.actL_assoc (C.tensorObj X.obj A) B m.obj).trans
                (M.actL_assoc X.obj A (M.actL B m.obj))))))) := by
    rw [eqToHom_trans]
    have hR : eqToHom ((M.actL_assoc X.obj (C.tensorObj A B) m.obj).trans
        (congrArg (M.actL X.obj) (M.actL_assoc A B m.obj))) =
        MS.comp (M.actLHom (eqToHom (C.tensor_assoc X.obj A B).symm) (MS.id m.obj))
          (eqToHom ((M.actL_assoc (C.tensorObj X.obj A) B m.obj).trans
            (M.actL_assoc X.obj A (M.actL B m.obj)))) := by
      rw [actL_eqToHom_left, eqToHom_trans]
    rw [hR, ← MS.comp_assoc, ← hL_m, hXhex]
    simp only [hL_m, actL_eqToHom_left, MS.comp_assoc]
  have hinter : MS.comp (M.actLHom (C.tensorHom (zIso X A).hom (CS.id B)) (MS.id m.obj))
      (MS.comp (eqToHom ((M.actL_assoc (C.tensorObj X.obj A) B m.obj).trans
          (M.actL_assoc X.obj A (M.actL B m.obj))))
        (M.actLHom (CS.id X.obj) (M.actLHom (CS.id A) (m.braid.iso B).hom))) =
      MS.comp (eqToHom (M.actL_assoc (C.tensorObj A X.obj) B m.obj))
        (MS.comp (M.actLHom (CS.id (C.tensorObj A X.obj)) (m.braid.iso B).hom)
          (MS.comp (eqToHom (M.act_mid (C.tensorObj A X.obj) m.obj B).symm)
            (MS.comp (M.actRHom (M.actLHom (zIso X A).hom (MS.id m.obj)) (CS.id B))
              (eqToHom ((M.act_mid (C.tensorObj X.obj A) m.obj B).trans
                (M.actL_assoc X.obj A (M.actR m.obj B))))))) := by
    have h1 := M.actLHom_assoc (zIso X A).hom (CS.id B) (MS.id m.obj)
    rw [M.actL_id] at h1
    have h2 : MS.comp (M.actLHom (zIso X A).hom (MS.id (M.actL B m.obj)))
        (M.actLHom (CS.id (C.tensorObj X.obj A)) (m.braid.iso B).hom) =
        MS.comp (M.actLHom (CS.id (C.tensorObj A X.obj)) (m.braid.iso B).hom)
          (M.actLHom (zIso X A).hom (MS.id (M.actR m.obj B))) := by
      rw [← M.actL_comp, ← M.actL_comp, CS.comp_id, CS.id_comp, MS.id_comp, MS.comp_id]
    have h3 : MS.comp (eqToHom (M.actL_assoc X.obj A (M.actL B m.obj)))
        (M.actLHom (CS.id X.obj) (M.actLHom (CS.id A) (m.braid.iso B).hom)) =
        MS.comp (M.actLHom (CS.id (C.tensorObj X.obj A)) (m.braid.iso B).hom)
          (eqToHom (M.actL_assoc X.obj A (M.actR m.obj B))) := by
      have ha := M.actLHom_assoc (CS.id X.obj) (CS.id A) (m.braid.iso B).hom
      rw [C.tensor_id] at ha
      exact ha.symm
    have h4 : MS.comp (M.actLHom (zIso X A).hom (MS.id (M.actR m.obj B)))
        (eqToHom (M.act_mid (C.tensorObj X.obj A) m.obj B).symm) =
        MS.comp (eqToHom (M.act_mid (C.tensorObj A X.obj) m.obj B).symm)
          (M.actRHom (M.actLHom (zIso X A).hom (MS.id m.obj)) (CS.id B)) := by
      have hm := act_mid_hom_symm M (zIso X A).hom (MS.id m.obj) (CS.id B)
      rw [M.actR_id] at hm
      exact hm
    have h4' : M.actLHom (zIso X A).hom (MS.id (M.actR m.obj B)) =
        MS.comp (eqToHom (M.act_mid (C.tensorObj A X.obj) m.obj B).symm)
          (MS.comp (M.actRHom (M.actLHom (zIso X A).hom (MS.id m.obj)) (CS.id B))
            (eqToHom (M.act_mid (C.tensorObj X.obj A) m.obj B))) := by
      apply comp_cancel_right_eqToHom (M.act_mid (C.tensorObj X.obj A) m.obj B).symm
      rw [h4, MS.comp_assoc, MS.comp_assoc, eqToHom_symm_comp, MS.comp_id]
    calc
      MS.comp (M.actLHom (C.tensorHom (zIso X A).hom (CS.id B)) (MS.id m.obj))
          (MS.comp (eqToHom ((M.actL_assoc (C.tensorObj X.obj A) B m.obj).trans
              (M.actL_assoc X.obj A (M.actL B m.obj))))
            (M.actLHom (CS.id X.obj) (M.actLHom (CS.id A) (m.braid.iso B).hom)))
          = MS.comp (MS.comp (M.actLHom (C.tensorHom (zIso X A).hom (CS.id B)) (MS.id m.obj))
              (eqToHom (M.actL_assoc (C.tensorObj X.obj A) B m.obj)))
              (MS.comp (eqToHom (M.actL_assoc X.obj A (M.actL B m.obj)))
                (M.actLHom (CS.id X.obj) (M.actLHom (CS.id A) (m.braid.iso B).hom))) := by
            rw [← eqToHom_trans, MS.comp_assoc, ← MS.comp_assoc (M.actLHom (C.tensorHom _ _) _)]
      _ = MS.comp (MS.comp (eqToHom (M.actL_assoc (C.tensorObj A X.obj) B m.obj))
            (M.actLHom (zIso X A).hom (MS.id (M.actL B m.obj))))
            (MS.comp (M.actLHom (CS.id (C.tensorObj X.obj A)) (m.braid.iso B).hom)
              (eqToHom (M.actL_assoc X.obj A (M.actR m.obj B)))) := by
            rw [h1, h3]
      _ = MS.comp (eqToHom (M.actL_assoc (C.tensorObj A X.obj) B m.obj))
            (MS.comp (MS.comp (M.actLHom (zIso X A).hom (MS.id (M.actL B m.obj)))
                (M.actLHom (CS.id (C.tensorObj X.obj A)) (m.braid.iso B).hom))
              (eqToHom (M.actL_assoc X.obj A (M.actR m.obj B)))) := by
            rw [MS.comp_assoc, ← MS.comp_assoc (M.actLHom (zIso X A).hom _)]
      _ = MS.comp (eqToHom (M.actL_assoc (C.tensorObj A X.obj) B m.obj))
            (MS.comp (M.actLHom (CS.id (C.tensorObj A X.obj)) (m.braid.iso B).hom)
              (MS.comp (M.actLHom (zIso X A).hom (MS.id (M.actR m.obj B)))
                (eqToHom (M.actL_assoc X.obj A (M.actR m.obj B))))) := by
            rw [h2, MS.comp_assoc]
      _ = MS.comp (eqToHom (M.actL_assoc (C.tensorObj A X.obj) B m.obj))
            (MS.comp (M.actLHom (CS.id (C.tensorObj A X.obj)) (m.braid.iso B).hom)
              (MS.comp (eqToHom (M.act_mid (C.tensorObj A X.obj) m.obj B).symm)
                (MS.comp (M.actRHom (M.actLHom (zIso X A).hom (MS.id m.obj)) (CS.id B))
                  (eqToHom ((M.act_mid (C.tensorObj X.obj A) m.obj B).trans
                    (M.actL_assoc X.obj A (M.actR m.obj B))))))) := by
            rw [h4', MS.comp_assoc, MS.comp_assoc, eqToHom_trans]
  have hfac1 : MS.comp (M.actLHom (C.tensorHom (CS.id A) (zIso X B).hom) (MS.id m.obj))
      (eqToHom (M.actL_assoc A (C.tensorObj X.obj B) m.obj)) =
      MS.comp (eqToHom (M.actL_assoc A (C.tensorObj B X.obj) m.obj))
        (M.actLHom (CS.id A) (M.actLHom (zIso X B).hom (MS.id m.obj))) :=
    M.actLHom_assoc (CS.id A) (zIso X B).hom (MS.id m.obj)
  have hfac2 : MS.comp (M.actLHom (CS.id (C.tensorObj A X.obj)) (m.braid.iso B).hom)
      (eqToHom (M.actL_assoc A X.obj (M.actR m.obj B))) =
      MS.comp (eqToHom (M.actL_assoc A X.obj (M.actL B m.obj)))
        (M.actLHom (CS.id A) (M.actLHom (CS.id X.obj) (m.braid.iso B).hom)) := by
    have ha := M.actLHom_assoc (CS.id A) (CS.id X.obj) (m.braid.iso B).hom
    rw [C.tensor_id] at ha
    exact ha
  have hfac3 : MS.comp (eqToHom (M.act_mid X.obj (M.actL A m.obj) B))
      (M.actLHom (CS.id X.obj) (M.actRHom (m.braid.iso A).hom (CS.id B))) =
      MS.comp (M.actRHom (M.actLHom (CS.id X.obj) (m.braid.iso A).hom) (CS.id B))
        (eqToHom (M.act_mid X.obj (M.actR m.obj A) B)) :=
    (M.act_mid_hom (CS.id X.obj) (m.braid.iso A).hom (CS.id B)).symm
  have hLHS : MS.comp (MS.comp (eqToHom (M.actL_assoc (C.tensorObj A B) X.obj m.obj).symm)
        (MS.comp (M.actLHom (zIso X (C.tensorObj A B)).hom (MS.id m.obj))
          (MS.comp (eqToHom (M.actL_assoc X.obj (C.tensorObj A B) m.obj))
            (MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso (C.tensorObj A B)).hom)
              (eqToHom (M.act_mid X.obj m.obj (C.tensorObj A B)).symm)))))
        (eqToHom (M.actR_assoc (M.actL X.obj m.obj) A B)) =
      MS.comp (eqToHom ((M.actL_assoc (C.tensorObj A B) X.obj m.obj).symm.trans
          ((congrArg (fun Z => M.actL Z m.obj) (C.tensor_assoc A B X.obj)).trans
            (M.actL_assoc A (C.tensorObj B X.obj) m.obj))))
        (MS.comp (M.actLHom (CS.id A) (M.actLHom (zIso X B).hom (MS.id m.obj)))
          (MS.comp (eqToHom ((M.actL_assoc A (C.tensorObj X.obj B) m.obj).symm.trans
              ((congrArg (fun Z => M.actL Z m.obj) (C.tensor_assoc A X.obj B).symm).trans
                ((M.actL_assoc (C.tensorObj A X.obj) B m.obj).trans
                  (M.actL_assoc A X.obj (M.actL B m.obj))))))
            (MS.comp (M.actLHom (CS.id A) (M.actLHom (CS.id X.obj) (m.braid.iso B).hom))
              (MS.comp (eqToHom ((M.actL_assoc A X.obj (M.actR m.obj B)).symm.trans
                  (M.act_mid (C.tensorObj A X.obj) m.obj B).symm))
                (MS.comp (M.actRHom (M.actLHom (zIso X A).hom (MS.id m.obj)) (CS.id B))
                  (MS.comp (eqToHom (((M.act_mid (C.tensorObj X.obj A) m.obj B).trans
                      (M.actL_assoc X.obj A (M.actR m.obj B))).trans
                        ((congrArg (M.actL X.obj) (M.act_mid A m.obj B).symm).trans
                          (M.act_mid X.obj (M.actL A m.obj) B).symm)))
                    (MS.comp (M.actRHom (M.actLHom (CS.id X.obj) (m.braid.iso A).hom) (CS.id B))
                      (eqToHom (congrArg (fun z => M.actR z B) (M.act_mid X.obj m.obj A).symm))))))))) := by
    have h1' : M.actLHom (C.tensorHom (CS.id A) (zIso X B).hom) (MS.id m.obj) =
        MS.comp (eqToHom (M.actL_assoc A (C.tensorObj B X.obj) m.obj))
          (MS.comp (M.actLHom (CS.id A) (M.actLHom (zIso X B).hom (MS.id m.obj)))
            (eqToHom (M.actL_assoc A (C.tensorObj X.obj B) m.obj).symm)) := by
      apply comp_cancel_right_eqToHom (M.actL_assoc A (C.tensorObj X.obj B) m.obj)
      rw [hfac1, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
    have h2' : M.actLHom (CS.id (C.tensorObj A X.obj)) (m.braid.iso B).hom =
        MS.comp (eqToHom (M.actL_assoc A X.obj (M.actL B m.obj)))
          (MS.comp (M.actLHom (CS.id A) (M.actLHom (CS.id X.obj) (m.braid.iso B).hom))
            (eqToHom (M.actL_assoc A X.obj (M.actR m.obj B)).symm)) := by
      apply comp_cancel_right_eqToHom (M.actL_assoc A X.obj (M.actR m.obj B))
      rw [hfac2, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
    have h3' : M.actLHom (CS.id X.obj) (M.actRHom (m.braid.iso A).hom (CS.id B)) =
        MS.comp (eqToHom (M.act_mid X.obj (M.actL A m.obj) B).symm)
          (MS.comp (M.actRHom (M.actLHom (CS.id X.obj) (m.braid.iso A).hom) (CS.id B))
            (eqToHom (M.act_mid X.obj (M.actR m.obj A) B))) := by
      apply comp_cancel_left_eqToHom (M.act_mid X.obj (M.actL A m.obj) B)
      rw [hfac3, ← MS.comp_assoc, eqToHom_symm_comp, MS.id_comp]
    rw [MS.comp_assoc, MS.comp_assoc, MS.comp_assoc, MS.comp_assoc, hR_m]
    rw [← MS.comp_assoc (eqToHom (M.actL_assoc X.obj (C.tensorObj A B) m.obj)),
        ← MS.comp_assoc (M.actLHom (zIso X (C.tensorObj A B)).hom (MS.id m.obj)),
        hX_step]
    simp only [MS.comp_assoc]
    rw [← MS.comp_assoc _ (M.actLHom (CS.id X.obj) (M.actLHom (CS.id A) (m.braid.iso B).hom)),
        ← MS.comp_assoc (M.actLHom (C.tensorHom (zIso X A).hom (CS.id B)) (MS.id m.obj)),
        hinter]
    rw [h1', h2', h3']
    simp only [MS.comp_assoc, eqToHom_comp_assoc, eqToHom_trans]
  have hRHS : MS.comp (eqToHom (M.actL_assoc A B (M.actL X.obj m.obj)))
        (MS.comp (M.actLHom (CS.id A)
          (MS.comp (eqToHom (M.actL_assoc B X.obj m.obj).symm)
            (MS.comp (M.actLHom (zIso X B).hom (MS.id m.obj))
              (MS.comp (eqToHom (M.actL_assoc X.obj B m.obj))
                (MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso B).hom)
                  (eqToHom (M.act_mid X.obj m.obj B).symm))))))
          (MS.comp (eqToHom (M.act_mid A (M.actL X.obj m.obj) B).symm)
            (M.actRHom
              (MS.comp (eqToHom (M.actL_assoc A X.obj m.obj).symm)
                (MS.comp (M.actLHom (zIso X A).hom (MS.id m.obj))
                  (MS.comp (eqToHom (M.actL_assoc X.obj A m.obj))
                    (MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso A).hom)
                      (eqToHom (M.act_mid X.obj m.obj A).symm)))))
              (CS.id B)))) =
      MS.comp (eqToHom ((M.actL_assoc (C.tensorObj A B) X.obj m.obj).symm.trans
          ((congrArg (fun Z => M.actL Z m.obj) (C.tensor_assoc A B X.obj)).trans
            (M.actL_assoc A (C.tensorObj B X.obj) m.obj))))
        (MS.comp (M.actLHom (CS.id A) (M.actLHom (zIso X B).hom (MS.id m.obj)))
          (MS.comp (eqToHom ((M.actL_assoc A (C.tensorObj X.obj B) m.obj).symm.trans
              ((congrArg (fun Z => M.actL Z m.obj) (C.tensor_assoc A X.obj B).symm).trans
                ((M.actL_assoc (C.tensorObj A X.obj) B m.obj).trans
                  (M.actL_assoc A X.obj (M.actL B m.obj))))))
            (MS.comp (M.actLHom (CS.id A) (M.actLHom (CS.id X.obj) (m.braid.iso B).hom))
              (MS.comp (eqToHom ((M.actL_assoc A X.obj (M.actR m.obj B)).symm.trans
                  (M.act_mid (C.tensorObj A X.obj) m.obj B).symm))
                (MS.comp (M.actRHom (M.actLHom (zIso X A).hom (MS.id m.obj)) (CS.id B))
                  (MS.comp (eqToHom (((M.act_mid (C.tensorObj X.obj A) m.obj B).trans
                      (M.actL_assoc X.obj A (M.actR m.obj B))).trans
                        ((congrArg (M.actL X.obj) (M.act_mid A m.obj B).symm).trans
                          (M.act_mid X.obj (M.actL A m.obj) B).symm)))
                    (MS.comp (M.actRHom (M.actLHom (CS.id X.obj) (m.braid.iso A).hom) (CS.id B))
                      (eqToHom (congrArg (fun z => M.actR z B) (M.act_mid X.obj m.obj A).symm))))))))) := by
    have hLcomp : ∀ {u v w : MS.Obj} (f : MS.Hom u v) (g : MS.Hom v w),
        M.actLHom (CS.id A) (MS.comp f g) =
          MS.comp (M.actLHom (CS.id A) f) (M.actLHom (CS.id A) g) := by
      intro u v w f g; rw [← M.actL_comp, CS.id_comp]
    have hRcomp : ∀ {u v w : MS.Obj} (f : MS.Hom u v) (g : MS.Hom v w),
        M.actRHom (MS.comp f g) (CS.id B) =
          MS.comp (M.actRHom f (CS.id B)) (M.actRHom g (CS.id B)) := by
      intro u v w f g; rw [← M.actR_comp, CS.id_comp]
    simp only [hLcomp, hRcomp, actL_eqToHom_right, actR_eqToHom_left,
        MS.comp_assoc, eqToHom_comp_assoc]
  rw [hLHS, ← hRHS]

private def actLObj {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (X : RelCenterObj (regBimod C)) (m : RelCenterObj M) : RelCenterObj M where
  obj := M.actL X.obj m.obj
  braid :=
    { iso := actLIso M X m
      naturality := actL_naturality M X m
      unit_eq := actL_unit_eq M X m
      hexagon := actL_hexagon M X m }

private def actLHomZ {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    {X Y : RelCenterObj (regBimod C)} {m n : RelCenterObj M}
    (f : RelCenterHom X Y) (g : RelCenterHom m n) :
    RelCenterHom (actLObj M X m) (actLObj M Y n) where
  mor := M.actLHom f.mor g.mor
  comm := fun A => by
    dsimp only [actLObj, actLIso, isoComp, isoEqToHom, isoActL, isoId]
    have h1 := actLHom_assoc_symm M (CS.id A) f.mor g.mor
    have h2 : MS.comp (M.actLHom (C.tensorHom (CS.id A) f.mor) g.mor)
        (M.actLHom (zIso Y A).hom (MS.id n.obj)) =
        MS.comp (M.actLHom (zIso X A).hom (MS.id m.obj))
          (M.actLHom (C.tensorHom f.mor (CS.id A)) g.mor) := by
      rw [← M.actL_comp, ← M.actL_comp, MS.comp_id, MS.id_comp]
      congr 1
      exact zHom_comm f A
    have h3 := M.actLHom_assoc f.mor (CS.id A) g.mor
    have h4 : MS.comp (M.actLHom f.mor (M.actLHom (CS.id A) g.mor))
        (M.actLHom (CS.id Y.obj) (n.braid.iso A).hom) =
        MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso A).hom)
          (M.actLHom f.mor (M.actRHom g.mor (CS.id A))) := by
      rw [← M.actL_comp, ← M.actL_comp, CS.comp_id, CS.id_comp]
      congr 1
      exact g.comm A
    have h5 := act_mid_hom_symm M f.mor g.mor (CS.id A)
    calc
      MS.comp (M.actLHom (CS.id A) (M.actLHom f.mor g.mor))
          (MS.comp (eqToHom (M.actL_assoc A Y.obj n.obj).symm)
            (MS.comp (M.actLHom (zIso Y A).hom (MS.id n.obj))
              (MS.comp (eqToHom (M.actL_assoc Y.obj A n.obj))
                (MS.comp (M.actLHom (CS.id Y.obj) (n.braid.iso A).hom)
                  (eqToHom (M.act_mid Y.obj n.obj A).symm)))))
          = MS.comp (MS.comp (M.actLHom (CS.id A) (M.actLHom f.mor g.mor))
              (eqToHom (M.actL_assoc A Y.obj n.obj).symm))
              (MS.comp (M.actLHom (zIso Y A).hom (MS.id n.obj))
                (MS.comp (eqToHom (M.actL_assoc Y.obj A n.obj))
                  (MS.comp (M.actLHom (CS.id Y.obj) (n.braid.iso A).hom)
                    (eqToHom (M.act_mid Y.obj n.obj A).symm)))) := (MS.comp_assoc _ _ _).symm
      _ = MS.comp (eqToHom (M.actL_assoc A X.obj m.obj).symm)
            (MS.comp (MS.comp (M.actLHom (C.tensorHom (CS.id A) f.mor) g.mor)
                (M.actLHom (zIso Y A).hom (MS.id n.obj)))
              (MS.comp (eqToHom (M.actL_assoc Y.obj A n.obj))
                (MS.comp (M.actLHom (CS.id Y.obj) (n.braid.iso A).hom)
                  (eqToHom (M.act_mid Y.obj n.obj A).symm)))) := by
            rw [h1, MS.comp_assoc, MS.comp_assoc]
      _ = MS.comp (eqToHom (M.actL_assoc A X.obj m.obj).symm)
            (MS.comp (M.actLHom (zIso X A).hom (MS.id m.obj))
              (MS.comp (MS.comp (M.actLHom (C.tensorHom f.mor (CS.id A)) g.mor)
                  (eqToHom (M.actL_assoc Y.obj A n.obj)))
                (MS.comp (M.actLHom (CS.id Y.obj) (n.braid.iso A).hom)
                  (eqToHom (M.act_mid Y.obj n.obj A).symm)))) := by
            rw [h2, MS.comp_assoc, MS.comp_assoc]
      _ = MS.comp (eqToHom (M.actL_assoc A X.obj m.obj).symm)
            (MS.comp (M.actLHom (zIso X A).hom (MS.id m.obj))
              (MS.comp (eqToHom (M.actL_assoc X.obj A m.obj))
                (MS.comp (MS.comp (M.actLHom f.mor (M.actLHom (CS.id A) g.mor))
                    (M.actLHom (CS.id Y.obj) (n.braid.iso A).hom))
                  (eqToHom (M.act_mid Y.obj n.obj A).symm)))) := by
            rw [h3, MS.comp_assoc, MS.comp_assoc]
      _ = MS.comp (eqToHom (M.actL_assoc A X.obj m.obj).symm)
            (MS.comp (M.actLHom (zIso X A).hom (MS.id m.obj))
              (MS.comp (eqToHom (M.actL_assoc X.obj A m.obj))
                (MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso A).hom)
                  (MS.comp (M.actLHom f.mor (M.actRHom g.mor (CS.id A)))
                    (eqToHom (M.act_mid Y.obj n.obj A).symm))))) := by
            rw [h4, MS.comp_assoc]
      _ = MS.comp (MS.comp (eqToHom (M.actL_assoc A X.obj m.obj).symm)
            (MS.comp (M.actLHom (zIso X A).hom (MS.id m.obj))
              (MS.comp (eqToHom (M.actL_assoc X.obj A m.obj))
                (MS.comp (M.actLHom (CS.id X.obj) (m.braid.iso A).hom)
                  (eqToHom (M.act_mid X.obj m.obj A).symm)))))
            (M.actRHom (M.actLHom f.mor g.mor) (CS.id A)) := by
            rw [h5, MS.comp_assoc, MS.comp_assoc, MS.comp_assoc, MS.comp_assoc]

/-! ### Right action `m ◁ X` of `Z(C)` on `Z_C(M)` -/

private def actRIso {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (m : RelCenterObj M) (X : RelCenterObj (regBimod C)) (A : CS.Obj) :
    CatIso MS (M.actL A (M.actR m.obj X.obj)) (M.actR (M.actR m.obj X.obj) A) :=
  isoComp (isoEqToHom (M.act_mid A m.obj X.obj).symm)
    (isoComp (isoActR M (m.braid.iso A) (isoId CS X.obj))
      (isoComp (isoEqToHom (M.actR_assoc m.obj A X.obj).symm)
        (isoComp (isoActR M (isoId MS m.obj) (zIso X A))
          (isoEqToHom (M.actR_assoc m.obj X.obj A)))))

private theorem actR_naturality {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (m : RelCenterObj M) (X : RelCenterObj (regBimod C)) {A B : CS.Obj} (f : CS.Hom A B) :
    MS.comp (M.actLHom f (MS.id (M.actR m.obj X.obj))) (actRIso M m X B).hom =
      MS.comp (actRIso M m X A).hom (M.actRHom (MS.id (M.actR m.obj X.obj)) f) := by
  dsimp only [actRIso, isoComp, isoEqToHom, isoActR, isoId]
  have h1 : MS.comp (M.actLHom f (MS.id (M.actR m.obj X.obj)))
      (eqToHom (M.act_mid B m.obj X.obj).symm) =
      MS.comp (eqToHom (M.act_mid A m.obj X.obj).symm)
        (M.actRHom (M.actLHom f (MS.id m.obj)) (CS.id X.obj)) := by
    have hm := act_mid_hom_symm M f (MS.id m.obj) (CS.id X.obj)
    rw [M.actR_id] at hm
    exact hm
  have h2 : MS.comp (M.actRHom (M.actLHom f (MS.id m.obj)) (CS.id X.obj))
      (M.actRHom (m.braid.iso B).hom (CS.id X.obj)) =
      MS.comp (M.actRHom (m.braid.iso A).hom (CS.id X.obj))
        (M.actRHom (M.actRHom (MS.id m.obj) f) (CS.id X.obj)) := by
    rw [← M.actR_comp, ← M.actR_comp, CS.id_comp]
    congr 1
    exact m.braid.naturality f
  have h3 := actRHom_assoc_symm M (MS.id m.obj) f (CS.id X.obj)
  have h4 : MS.comp (M.actRHom (MS.id m.obj) (C.tensorHom f (CS.id X.obj)))
      (M.actRHom (MS.id m.obj) (zIso X B).hom) =
      MS.comp (M.actRHom (MS.id m.obj) (zIso X A).hom)
        (M.actRHom (MS.id m.obj) (C.tensorHom (CS.id X.obj) f)) := by
    rw [← M.actR_comp, ← M.actR_comp, MS.id_comp]
    congr 1
    exact zIso_nat X f
  have h5 : MS.comp (M.actRHom (MS.id m.obj) (C.tensorHom (CS.id X.obj) f))
      (eqToHom (M.actR_assoc m.obj X.obj B)) =
      MS.comp (eqToHom (M.actR_assoc m.obj X.obj A))
        (M.actRHom (MS.id (M.actR m.obj X.obj)) f) := by
    have ha := M.actRHom_assoc (MS.id m.obj) (CS.id X.obj) f
    rw [M.actR_id] at ha
    exact ha
  calc
    MS.comp (M.actLHom f (MS.id (M.actR m.obj X.obj)))
        (MS.comp (eqToHom (M.act_mid B m.obj X.obj).symm)
          (MS.comp (M.actRHom (m.braid.iso B).hom (CS.id X.obj))
            (MS.comp (eqToHom (M.actR_assoc m.obj B X.obj).symm)
              (MS.comp (M.actRHom (MS.id m.obj) (zIso X B).hom)
                (eqToHom (M.actR_assoc m.obj X.obj B))))))
        = MS.comp (MS.comp (M.actLHom f (MS.id (M.actR m.obj X.obj)))
            (eqToHom (M.act_mid B m.obj X.obj).symm))
            (MS.comp (M.actRHom (m.braid.iso B).hom (CS.id X.obj))
              (MS.comp (eqToHom (M.actR_assoc m.obj B X.obj).symm)
                (MS.comp (M.actRHom (MS.id m.obj) (zIso X B).hom)
                  (eqToHom (M.actR_assoc m.obj X.obj B))))) := (MS.comp_assoc _ _ _).symm
    _ = MS.comp (eqToHom (M.act_mid A m.obj X.obj).symm)
          (MS.comp (MS.comp (M.actRHom (M.actLHom f (MS.id m.obj)) (CS.id X.obj))
              (M.actRHom (m.braid.iso B).hom (CS.id X.obj)))
            (MS.comp (eqToHom (M.actR_assoc m.obj B X.obj).symm)
              (MS.comp (M.actRHom (MS.id m.obj) (zIso X B).hom)
                (eqToHom (M.actR_assoc m.obj X.obj B))))) := by
          rw [h1, MS.comp_assoc, MS.comp_assoc]
    _ = MS.comp (eqToHom (M.act_mid A m.obj X.obj).symm)
          (MS.comp (M.actRHom (m.braid.iso A).hom (CS.id X.obj))
            (MS.comp (MS.comp (M.actRHom (M.actRHom (MS.id m.obj) f) (CS.id X.obj))
                (eqToHom (M.actR_assoc m.obj B X.obj).symm))
              (MS.comp (M.actRHom (MS.id m.obj) (zIso X B).hom)
                (eqToHom (M.actR_assoc m.obj X.obj B))))) := by
          rw [h2, MS.comp_assoc, MS.comp_assoc]
    _ = MS.comp (eqToHom (M.act_mid A m.obj X.obj).symm)
          (MS.comp (M.actRHom (m.braid.iso A).hom (CS.id X.obj))
            (MS.comp (eqToHom (M.actR_assoc m.obj A X.obj).symm)
              (MS.comp (MS.comp (M.actRHom (MS.id m.obj) (C.tensorHom f (CS.id X.obj)))
                  (M.actRHom (MS.id m.obj) (zIso X B).hom))
                (eqToHom (M.actR_assoc m.obj X.obj B))))) := by
          rw [h3, MS.comp_assoc, MS.comp_assoc]
    _ = MS.comp (eqToHom (M.act_mid A m.obj X.obj).symm)
          (MS.comp (M.actRHom (m.braid.iso A).hom (CS.id X.obj))
            (MS.comp (eqToHom (M.actR_assoc m.obj A X.obj).symm)
              (MS.comp (M.actRHom (MS.id m.obj) (zIso X A).hom)
                (MS.comp (M.actRHom (MS.id m.obj) (C.tensorHom (CS.id X.obj) f))
                  (eqToHom (M.actR_assoc m.obj X.obj B)))))) := by
          rw [h4, MS.comp_assoc]
    _ = MS.comp (MS.comp (eqToHom (M.act_mid A m.obj X.obj).symm)
          (MS.comp (M.actRHom (m.braid.iso A).hom (CS.id X.obj))
            (MS.comp (eqToHom (M.actR_assoc m.obj A X.obj).symm)
              (MS.comp (M.actRHom (MS.id m.obj) (zIso X A).hom)
                (eqToHom (M.actR_assoc m.obj X.obj A))))))
          (M.actRHom (MS.id (M.actR m.obj X.obj)) f) := by
          rw [h5, MS.comp_assoc, MS.comp_assoc, MS.comp_assoc, MS.comp_assoc]

private theorem actR_unit_eq {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (m : RelCenterObj M) (X : RelCenterObj (regBimod C)) :
    MS.comp (actRIso M m X C.unit).hom (eqToHom (M.actR_unit (M.actR m.obj X.obj))) =
      eqToHom (M.actL_unit (M.actR m.obj X.obj)) := by
  dsimp only [actRIso, isoComp, isoEqToHom, isoActR, isoId]
  have hX_u : MS.comp (M.actRHom (MS.id m.obj) (zIso X C.unit).hom)
      (MS.comp (eqToHom (M.actR_assoc m.obj X.obj C.unit))
        (eqToHom (M.actR_unit (M.actR m.obj X.obj)))) =
      eqToHom (congrArg (M.actR m.obj) (C.unit_left X.obj)) := by
    rw [eqToHom_trans]
    have hR : eqToHom ((M.actR_assoc m.obj X.obj C.unit).trans (M.actR_unit (M.actR m.obj X.obj))) =
        M.actRHom (MS.id m.obj) (eqToHom (C.unit_right X.obj)) := by
      rw [actR_eqToHom_right]
    rw [hR, ← M.actR_comp, MS.id_comp, zIso_unit, actR_eqToHom_right]
  have hm_u : MS.comp (M.actRHom (m.braid.iso C.unit).hom (CS.id X.obj))
      (MS.comp (eqToHom (M.actR_assoc m.obj C.unit X.obj).symm)
        (eqToHom (congrArg (M.actR m.obj) (C.unit_left X.obj)))) =
      eqToHom (congrArg (fun z => M.actR z X.obj) (M.actL_unit m.obj)) := by
    rw [eqToHom_trans]
    have hR : eqToHom ((M.actR_assoc m.obj C.unit X.obj).symm.trans
        (congrArg (M.actR m.obj) (C.unit_left X.obj))) =
        M.actRHom (eqToHom (M.actR_unit m.obj)) (CS.id X.obj) := by
      rw [actR_eqToHom_left]
    rw [hR, ← M.actR_comp, CS.id_comp, m.braid.unit_eq, actR_eqToHom_left]
  simp only [MS.comp_assoc]
  rw [hX_u, hm_u, eqToHom_trans]

private theorem actR_hexagon {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (m : RelCenterObj M) (X : RelCenterObj (regBimod C)) (A B : CS.Obj) :
    MS.comp (actRIso M m X (C.tensorObj A B)).hom (eqToHom (M.actR_assoc (M.actR m.obj X.obj) A B)) =
      MS.comp (eqToHom (M.actL_assoc A B (M.actR m.obj X.obj)))
        (MS.comp (M.actLHom (CS.id A) (actRIso M m X B).hom)
          (MS.comp (eqToHom (M.act_mid A (M.actR m.obj X.obj) B).symm)
            (M.actRHom (actRIso M m X A).hom (CS.id B)))) := by
  dsimp only [actRIso, isoComp, isoEqToHom, isoActR, isoId]
  have hXhex := zIso_hex X A B
  have hmhex := m.braid.hexagon A B
  have hR_m : ∀ {u v w : CS.Obj} (f : CS.Hom u v) (g : CS.Hom v w),
      M.actRHom (MS.id m.obj) (CS.comp f g) =
        MS.comp (M.actRHom (MS.id m.obj) f) (M.actRHom (MS.id m.obj) g) := by
    intro u v w f g; rw [← M.actR_comp, MS.id_comp]
  have hR_X_id : ∀ {u v w : MS.Obj} (f : MS.Hom u v) (g : MS.Hom v w),
      M.actRHom (MS.comp f g) (CS.id X.obj) =
        MS.comp (M.actRHom f (CS.id X.obj)) (M.actRHom g (CS.id X.obj)) := by
    intro u v w f g; rw [← M.actR_comp, CS.id_comp]
  have hR_X : MS.comp (M.actRHom (MS.id m.obj) (zIso X (C.tensorObj A B)).hom)
      (MS.comp (eqToHom (M.actR_assoc m.obj X.obj (C.tensorObj A B)))
        (eqToHom (M.actR_assoc (M.actR m.obj X.obj) A B))) =
      MS.comp (eqToHom (congrArg (M.actR m.obj) (C.tensor_assoc A B X.obj)))
        (MS.comp (M.actRHom (MS.id m.obj) (C.tensorHom (CS.id A) (zIso X B).hom))
          (MS.comp (eqToHom (congrArg (M.actR m.obj) (C.tensor_assoc A X.obj B).symm))
            (MS.comp (M.actRHom (MS.id m.obj) (C.tensorHom (zIso X A).hom (CS.id B)))
              (eqToHom ((M.actR_assoc m.obj (C.tensorObj X.obj A) B).trans
                (congrArg (fun z => M.actR z B) (M.actR_assoc m.obj X.obj A))))))) := by
    rw [eqToHom_trans]
    have hstep1 : eqToHom ((M.actR_assoc m.obj X.obj (C.tensorObj A B)).trans
        (M.actR_assoc (M.actR m.obj X.obj) A B)) =
        MS.comp (M.actRHom (MS.id m.obj) (eqToHom (C.tensor_assoc X.obj A B).symm))
          (eqToHom ((M.actR_assoc m.obj (C.tensorObj X.obj A) B).trans
            (congrArg (fun z => M.actR z B) (M.actR_assoc m.obj X.obj A)))) := by
      rw [actR_eqToHom_right, eqToHom_trans]
    rw [hstep1, ← MS.comp_assoc, ← hR_m, hXhex]
    simp only [hR_m, actR_eqToHom_right, MS.comp_assoc]
  have hm_step : MS.comp (M.actRHom (m.braid.iso (C.tensorObj A B)).hom (CS.id X.obj))
      (MS.comp (eqToHom (M.actR_assoc m.obj (C.tensorObj A B) X.obj).symm)
        (eqToHom (congrArg (M.actR m.obj) (C.tensor_assoc A B X.obj)))) =
      MS.comp (eqToHom (congrArg (fun z => M.actR z X.obj) (M.actL_assoc A B m.obj)))
        (MS.comp (M.actRHom (M.actLHom (CS.id A) (m.braid.iso B).hom) (CS.id X.obj))
          (MS.comp (eqToHom (congrArg (fun z => M.actR z X.obj) (M.act_mid A m.obj B).symm))
            (MS.comp (M.actRHom (M.actRHom (m.braid.iso A).hom (CS.id B)) (CS.id X.obj))
              (eqToHom ((M.actR_assoc (M.actR m.obj A) B X.obj).symm.trans
                (M.actR_assoc m.obj A (C.tensorObj B X.obj)).symm))))) := by
    rw [eqToHom_trans]
    have hR : eqToHom ((M.actR_assoc m.obj (C.tensorObj A B) X.obj).symm.trans
        (congrArg (M.actR m.obj) (C.tensor_assoc A B X.obj))) =
        MS.comp (M.actRHom (eqToHom (M.actR_assoc m.obj A B)) (CS.id X.obj))
          (eqToHom ((M.actR_assoc (M.actR m.obj A) B X.obj).symm.trans
            (M.actR_assoc m.obj A (C.tensorObj B X.obj)).symm)) := by
      rw [actR_eqToHom_left, eqToHom_trans]
    rw [hR, ← MS.comp_assoc, ← hR_X_id, hmhex]
    simp only [hR_X_id, actR_eqToHom_left, MS.comp_assoc]
  have hinter : MS.comp (M.actRHom (M.actRHom (m.braid.iso A).hom (CS.id B)) (CS.id X.obj))
      (MS.comp (eqToHom ((M.actR_assoc (M.actR m.obj A) B X.obj).symm.trans
          (M.actR_assoc m.obj A (C.tensorObj B X.obj)).symm))
        (M.actRHom (MS.id m.obj) (C.tensorHom (CS.id A) (zIso X B).hom))) =
      MS.comp (eqToHom (M.actR_assoc (M.actL A m.obj) B X.obj).symm)
        (MS.comp (M.actRHom (MS.id (M.actL A m.obj)) (zIso X B).hom)
          (MS.comp (eqToHom (M.actR_assoc (M.actL A m.obj) X.obj B))
            (MS.comp (M.actRHom (M.actRHom (m.braid.iso A).hom (CS.id X.obj)) (CS.id B))
              (eqToHom ((M.actR_assoc (M.actR m.obj A) X.obj B).symm.trans
                (M.actR_assoc m.obj A (C.tensorObj X.obj B)).symm))))) := by
    have h1 := actRHom_assoc_symm M (m.braid.iso A).hom (CS.id B) (CS.id X.obj)
    rw [C.tensor_id] at h1
    have h2 : MS.comp (M.actRHom (m.braid.iso A).hom (CS.id (C.tensorObj B X.obj)))
        (M.actRHom (MS.id (M.actR m.obj A)) (zIso X B).hom) =
        MS.comp (M.actRHom (MS.id (M.actL A m.obj)) (zIso X B).hom)
          (M.actRHom (m.braid.iso A).hom (CS.id (C.tensorObj X.obj B))) := by
      rw [← M.actR_comp, ← M.actR_comp, MS.comp_id, MS.id_comp, CS.id_comp, CS.comp_id]
    have h3 : MS.comp (eqToHom (M.actR_assoc m.obj A (C.tensorObj B X.obj)).symm)
        (M.actRHom (MS.id m.obj) (C.tensorHom (CS.id A) (zIso X B).hom)) =
        MS.comp (M.actRHom (MS.id (M.actR m.obj A)) (zIso X B).hom)
          (eqToHom (M.actR_assoc m.obj A (C.tensorObj X.obj B)).symm) := by
      have ha := M.actRHom_assoc (MS.id m.obj) (CS.id A) (zIso X B).hom
      rw [M.actR_id] at ha
      exact eqToHom_conj_move (M.actR_assoc m.obj A (C.tensorObj B X.obj))
        (M.actR_assoc m.obj A (C.tensorObj X.obj B)) ha
    have h4 : M.actRHom (m.braid.iso A).hom (CS.id (C.tensorObj X.obj B)) =
        MS.comp (eqToHom (M.actR_assoc (M.actL A m.obj) X.obj B))
          (MS.comp (M.actRHom (M.actRHom (m.braid.iso A).hom (CS.id X.obj)) (CS.id B))
            (eqToHom (M.actR_assoc (M.actR m.obj A) X.obj B).symm)) := by
      have ha := M.actRHom_assoc (m.braid.iso A).hom (CS.id X.obj) (CS.id B)
      rw [C.tensor_id] at ha
      apply comp_cancel_right_eqToHom (M.actR_assoc (M.actR m.obj A) X.obj B)
      rw [ha, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
    calc
      MS.comp (M.actRHom (M.actRHom (m.braid.iso A).hom (CS.id B)) (CS.id X.obj))
          (MS.comp (eqToHom ((M.actR_assoc (M.actR m.obj A) B X.obj).symm.trans
              (M.actR_assoc m.obj A (C.tensorObj B X.obj)).symm))
            (M.actRHom (MS.id m.obj) (C.tensorHom (CS.id A) (zIso X B).hom)))
          = MS.comp (MS.comp (M.actRHom (M.actRHom (m.braid.iso A).hom (CS.id B)) (CS.id X.obj))
              (eqToHom (M.actR_assoc (M.actR m.obj A) B X.obj).symm))
              (MS.comp (eqToHom (M.actR_assoc m.obj A (C.tensorObj B X.obj)).symm)
                (M.actRHom (MS.id m.obj) (C.tensorHom (CS.id A) (zIso X B).hom))) := by
            rw [← eqToHom_trans, MS.comp_assoc, ← MS.comp_assoc (M.actRHom (M.actRHom _ _) _)]
      _ = MS.comp (MS.comp (eqToHom (M.actR_assoc (M.actL A m.obj) B X.obj).symm)
            (M.actRHom (m.braid.iso A).hom (CS.id (C.tensorObj B X.obj))))
            (MS.comp (M.actRHom (MS.id (M.actR m.obj A)) (zIso X B).hom)
              (eqToHom (M.actR_assoc m.obj A (C.tensorObj X.obj B)).symm)) := by
            rw [h1, h3]
      _ = MS.comp (eqToHom (M.actR_assoc (M.actL A m.obj) B X.obj).symm)
            (MS.comp (MS.comp (M.actRHom (m.braid.iso A).hom (CS.id (C.tensorObj B X.obj)))
                (M.actRHom (MS.id (M.actR m.obj A)) (zIso X B).hom))
              (eqToHom (M.actR_assoc m.obj A (C.tensorObj X.obj B)).symm)) := by
            rw [MS.comp_assoc, ← MS.comp_assoc (M.actRHom (m.braid.iso A).hom _)]
      _ = MS.comp (eqToHom (M.actR_assoc (M.actL A m.obj) B X.obj).symm)
            (MS.comp (M.actRHom (MS.id (M.actL A m.obj)) (zIso X B).hom)
              (MS.comp (M.actRHom (m.braid.iso A).hom (CS.id (C.tensorObj X.obj B)))
                (eqToHom (M.actR_assoc m.obj A (C.tensorObj X.obj B)).symm))) := by
            rw [h2, MS.comp_assoc]
      _ = MS.comp (eqToHom (M.actR_assoc (M.actL A m.obj) B X.obj).symm)
            (MS.comp (M.actRHom (MS.id (M.actL A m.obj)) (zIso X B).hom)
              (MS.comp (eqToHom (M.actR_assoc (M.actL A m.obj) X.obj B))
                (MS.comp (M.actRHom (M.actRHom (m.braid.iso A).hom (CS.id X.obj)) (CS.id B))
                  (eqToHom ((M.actR_assoc (M.actR m.obj A) X.obj B).symm.trans
                    (M.actR_assoc m.obj A (C.tensorObj X.obj B)).symm))))) := by
            rw [h4, MS.comp_assoc, MS.comp_assoc, eqToHom_trans]
  have hfac1 : M.actRHom (M.actLHom (CS.id A) (m.braid.iso B).hom) (CS.id X.obj) =
      MS.comp (eqToHom (M.act_mid A (M.actL B m.obj) X.obj))
        (MS.comp (M.actLHom (CS.id A) (M.actRHom (m.braid.iso B).hom (CS.id X.obj)))
          (eqToHom (M.act_mid A (M.actR m.obj B) X.obj).symm)) := by
    apply comp_cancel_right_eqToHom (M.act_mid A (M.actR m.obj B) X.obj)
    rw [M.act_mid_hom, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
  have hfac2 : M.actRHom (MS.id (M.actL A m.obj)) (zIso X B).hom =
      MS.comp (eqToHom (M.act_mid A m.obj (C.tensorObj B X.obj)))
        (MS.comp (M.actLHom (CS.id A) (M.actRHom (MS.id m.obj) (zIso X B).hom))
          (eqToHom (M.act_mid A m.obj (C.tensorObj X.obj B)).symm)) := by
    have hm := M.act_mid_hom (CS.id A) (MS.id m.obj) (zIso X B).hom
    rw [M.actL_id] at hm
    apply comp_cancel_right_eqToHom (M.act_mid A m.obj (C.tensorObj X.obj B))
    rw [hm, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
  have hfac3 : M.actRHom (MS.id m.obj) (C.tensorHom (zIso X A).hom (CS.id B)) =
      MS.comp (eqToHom (M.actR_assoc m.obj (C.tensorObj A X.obj) B))
        (MS.comp (M.actRHom (M.actRHom (MS.id m.obj) (zIso X A).hom) (CS.id B))
          (eqToHom (M.actR_assoc m.obj (C.tensorObj X.obj A) B).symm)) := by
    apply comp_cancel_right_eqToHom (M.actR_assoc m.obj (C.tensorObj X.obj A) B)
    rw [M.actRHom_assoc, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
  have hLHS : MS.comp (MS.comp (eqToHom (M.act_mid (C.tensorObj A B) m.obj X.obj).symm)
        (MS.comp (M.actRHom (m.braid.iso (C.tensorObj A B)).hom (CS.id X.obj))
          (MS.comp (eqToHom (M.actR_assoc m.obj (C.tensorObj A B) X.obj).symm)
            (MS.comp (M.actRHom (MS.id m.obj) (zIso X (C.tensorObj A B)).hom)
              (eqToHom (M.actR_assoc m.obj X.obj (C.tensorObj A B)))))))
        (eqToHom (M.actR_assoc (M.actR m.obj X.obj) A B)) =
      MS.comp (eqToHom ((M.act_mid (C.tensorObj A B) m.obj X.obj).symm.trans
          ((congrArg (fun z => M.actR z X.obj) (M.actL_assoc A B m.obj)).trans
            (M.act_mid A (M.actL B m.obj) X.obj))))
        (MS.comp (M.actLHom (CS.id A) (M.actRHom (m.braid.iso B).hom (CS.id X.obj)))
          (MS.comp (eqToHom ((M.act_mid A (M.actR m.obj B) X.obj).symm.trans
              ((congrArg (fun z => M.actR z X.obj) (M.act_mid A m.obj B).symm).trans
                ((M.actR_assoc (M.actL A m.obj) B X.obj).symm.trans
                  (M.act_mid A m.obj (C.tensorObj B X.obj))))))
            (MS.comp (M.actLHom (CS.id A) (M.actRHom (MS.id m.obj) (zIso X B).hom))
              (MS.comp (eqToHom ((M.act_mid A m.obj (C.tensorObj X.obj B)).symm.trans
                  (M.actR_assoc (M.actL A m.obj) X.obj B)))
                (MS.comp (M.actRHom (M.actRHom (m.braid.iso A).hom (CS.id X.obj)) (CS.id B))
                  (MS.comp (eqToHom (((M.actR_assoc (M.actR m.obj A) X.obj B).symm.trans
                      (M.actR_assoc m.obj A (C.tensorObj X.obj B)).symm).trans
                        ((congrArg (M.actR m.obj) (C.tensor_assoc A X.obj B).symm).trans
                          (M.actR_assoc m.obj (C.tensorObj A X.obj) B))))
                    (MS.comp (M.actRHom (M.actRHom (MS.id m.obj) (zIso X A).hom) (CS.id B))
                      (eqToHom (congrArg (fun z => M.actR z B) (M.actR_assoc m.obj X.obj A)))))))))) := by
    rw [MS.comp_assoc, MS.comp_assoc, MS.comp_assoc, MS.comp_assoc, hR_X]
    rw [← MS.comp_assoc (eqToHom (M.actR_assoc m.obj (C.tensorObj A B) X.obj).symm),
        ← MS.comp_assoc (M.actRHom (m.braid.iso (C.tensorObj A B)).hom (CS.id X.obj)),
        hm_step]
    simp only [MS.comp_assoc]
    rw [← MS.comp_assoc _ (M.actRHom (MS.id m.obj) (C.tensorHom (CS.id A) (zIso X B).hom)),
        ← MS.comp_assoc (M.actRHom (M.actRHom (m.braid.iso A).hom (CS.id B)) (CS.id X.obj)),
        hinter]
    rw [hfac1, hfac2, hfac3]
    simp only [MS.comp_assoc, eqToHom_comp_assoc, eqToHom_trans]
  have hRHS : MS.comp (eqToHom (M.actL_assoc A B (M.actR m.obj X.obj)))
        (MS.comp (M.actLHom (CS.id A)
          (MS.comp (eqToHom (M.act_mid B m.obj X.obj).symm)
            (MS.comp (M.actRHom (m.braid.iso B).hom (CS.id X.obj))
              (MS.comp (eqToHom (M.actR_assoc m.obj B X.obj).symm)
                (MS.comp (M.actRHom (MS.id m.obj) (zIso X B).hom)
                  (eqToHom (M.actR_assoc m.obj X.obj B)))))))
          (MS.comp (eqToHom (M.act_mid A (M.actR m.obj X.obj) B).symm)
            (M.actRHom
              (MS.comp (eqToHom (M.act_mid A m.obj X.obj).symm)
                (MS.comp (M.actRHom (m.braid.iso A).hom (CS.id X.obj))
                  (MS.comp (eqToHom (M.actR_assoc m.obj A X.obj).symm)
                    (MS.comp (M.actRHom (MS.id m.obj) (zIso X A).hom)
                      (eqToHom (M.actR_assoc m.obj X.obj A))))))
              (CS.id B)))) =
      MS.comp (eqToHom ((M.act_mid (C.tensorObj A B) m.obj X.obj).symm.trans
          ((congrArg (fun z => M.actR z X.obj) (M.actL_assoc A B m.obj)).trans
            (M.act_mid A (M.actL B m.obj) X.obj))))
        (MS.comp (M.actLHom (CS.id A) (M.actRHom (m.braid.iso B).hom (CS.id X.obj)))
          (MS.comp (eqToHom ((M.act_mid A (M.actR m.obj B) X.obj).symm.trans
              ((congrArg (fun z => M.actR z X.obj) (M.act_mid A m.obj B).symm).trans
                ((M.actR_assoc (M.actL A m.obj) B X.obj).symm.trans
                  (M.act_mid A m.obj (C.tensorObj B X.obj))))))
            (MS.comp (M.actLHom (CS.id A) (M.actRHom (MS.id m.obj) (zIso X B).hom))
              (MS.comp (eqToHom ((M.act_mid A m.obj (C.tensorObj X.obj B)).symm.trans
                  (M.actR_assoc (M.actL A m.obj) X.obj B)))
                (MS.comp (M.actRHom (M.actRHom (m.braid.iso A).hom (CS.id X.obj)) (CS.id B))
                  (MS.comp (eqToHom (((M.actR_assoc (M.actR m.obj A) X.obj B).symm.trans
                      (M.actR_assoc m.obj A (C.tensorObj X.obj B)).symm).trans
                        ((congrArg (M.actR m.obj) (C.tensor_assoc A X.obj B).symm).trans
                          (M.actR_assoc m.obj (C.tensorObj A X.obj) B))))
                    (MS.comp (M.actRHom (M.actRHom (MS.id m.obj) (zIso X A).hom) (CS.id B))
                      (eqToHom (congrArg (fun z => M.actR z B) (M.actR_assoc m.obj X.obj A)))))))))) := by
    have hLcomp : ∀ {u v w : MS.Obj} (f : MS.Hom u v) (g : MS.Hom v w),
        M.actLHom (CS.id A) (MS.comp f g) =
          MS.comp (M.actLHom (CS.id A) f) (M.actLHom (CS.id A) g) := by
      intro u v w f g; rw [← M.actL_comp, CS.id_comp]
    have hRcomp : ∀ {u v w : MS.Obj} (f : MS.Hom u v) (g : MS.Hom v w),
        M.actRHom (MS.comp f g) (CS.id B) =
          MS.comp (M.actRHom f (CS.id B)) (M.actRHom g (CS.id B)) := by
      intro u v w f g; rw [← M.actR_comp, CS.id_comp]
    simp only [hLcomp, hRcomp, actL_eqToHom_right, actR_eqToHom_left,
        MS.comp_assoc, eqToHom_comp_assoc]
  rw [hLHS, ← hRHS]

private def actRObj {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (m : RelCenterObj M) (X : RelCenterObj (regBimod C)) : RelCenterObj M where
  obj := M.actR m.obj X.obj
  braid :=
    { iso := actRIso M m X
      naturality := actR_naturality M m X
      unit_eq := actR_unit_eq M m X
      hexagon := actR_hexagon M m X }

private def actRHomZ {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    {m n : RelCenterObj M} {X Y : RelCenterObj (regBimod C)}
    (g : RelCenterHom m n) (f : RelCenterHom X Y) :
    RelCenterHom (actRObj M m X) (actRObj M n Y) where
  mor := M.actRHom g.mor f.mor
  comm := fun A => by
    dsimp only [actRObj, actRIso, isoComp, isoEqToHom, isoActR, isoId]
    have h1 := act_mid_hom_symm M (CS.id A) g.mor f.mor
    have h2 : MS.comp (M.actRHom (M.actLHom (CS.id A) g.mor) f.mor)
        (M.actRHom (n.braid.iso A).hom (CS.id Y.obj)) =
        MS.comp (M.actRHom (m.braid.iso A).hom (CS.id X.obj))
          (M.actRHom (M.actRHom g.mor (CS.id A)) f.mor) := by
      rw [← M.actR_comp, ← M.actR_comp, CS.comp_id, CS.id_comp]
      congr 1
      exact g.comm A
    have h3 := actRHom_assoc_symm M g.mor (CS.id A) f.mor
    have h4 : MS.comp (M.actRHom g.mor (C.tensorHom (CS.id A) f.mor))
        (M.actRHom (MS.id n.obj) (zIso Y A).hom) =
        MS.comp (M.actRHom (MS.id m.obj) (zIso X A).hom)
          (M.actRHom g.mor (C.tensorHom f.mor (CS.id A))) := by
      rw [← M.actR_comp, ← M.actR_comp, MS.comp_id, MS.id_comp]
      congr 1
      exact zHom_comm f A
    have h5 := M.actRHom_assoc g.mor f.mor (CS.id A)
    calc
      MS.comp (M.actLHom (CS.id A) (M.actRHom g.mor f.mor))
          (MS.comp (eqToHom (M.act_mid A n.obj Y.obj).symm)
            (MS.comp (M.actRHom (n.braid.iso A).hom (CS.id Y.obj))
              (MS.comp (eqToHom (M.actR_assoc n.obj A Y.obj).symm)
                (MS.comp (M.actRHom (MS.id n.obj) (zIso Y A).hom)
                  (eqToHom (M.actR_assoc n.obj Y.obj A))))))
          = MS.comp (MS.comp (M.actLHom (CS.id A) (M.actRHom g.mor f.mor))
              (eqToHom (M.act_mid A n.obj Y.obj).symm))
              (MS.comp (M.actRHom (n.braid.iso A).hom (CS.id Y.obj))
                (MS.comp (eqToHom (M.actR_assoc n.obj A Y.obj).symm)
                  (MS.comp (M.actRHom (MS.id n.obj) (zIso Y A).hom)
                    (eqToHom (M.actR_assoc n.obj Y.obj A))))) := (MS.comp_assoc _ _ _).symm
      _ = MS.comp (eqToHom (M.act_mid A m.obj X.obj).symm)
            (MS.comp (MS.comp (M.actRHom (M.actLHom (CS.id A) g.mor) f.mor)
                (M.actRHom (n.braid.iso A).hom (CS.id Y.obj)))
              (MS.comp (eqToHom (M.actR_assoc n.obj A Y.obj).symm)
                (MS.comp (M.actRHom (MS.id n.obj) (zIso Y A).hom)
                  (eqToHom (M.actR_assoc n.obj Y.obj A))))) := by
            rw [h1, MS.comp_assoc, MS.comp_assoc]
      _ = MS.comp (eqToHom (M.act_mid A m.obj X.obj).symm)
            (MS.comp (M.actRHom (m.braid.iso A).hom (CS.id X.obj))
              (MS.comp (MS.comp (M.actRHom (M.actRHom g.mor (CS.id A)) f.mor)
                  (eqToHom (M.actR_assoc n.obj A Y.obj).symm))
                (MS.comp (M.actRHom (MS.id n.obj) (zIso Y A).hom)
                  (eqToHom (M.actR_assoc n.obj Y.obj A))))) := by
            rw [h2, MS.comp_assoc, MS.comp_assoc]
      _ = MS.comp (eqToHom (M.act_mid A m.obj X.obj).symm)
            (MS.comp (M.actRHom (m.braid.iso A).hom (CS.id X.obj))
              (MS.comp (eqToHom (M.actR_assoc m.obj A X.obj).symm)
                (MS.comp (MS.comp (M.actRHom g.mor (C.tensorHom (CS.id A) f.mor))
                    (M.actRHom (MS.id n.obj) (zIso Y A).hom))
                  (eqToHom (M.actR_assoc n.obj Y.obj A))))) := by
            rw [h3, MS.comp_assoc, MS.comp_assoc]
      _ = MS.comp (eqToHom (M.act_mid A m.obj X.obj).symm)
            (MS.comp (M.actRHom (m.braid.iso A).hom (CS.id X.obj))
              (MS.comp (eqToHom (M.actR_assoc m.obj A X.obj).symm)
                (MS.comp (M.actRHom (MS.id m.obj) (zIso X A).hom)
                  (MS.comp (M.actRHom g.mor (C.tensorHom f.mor (CS.id A)))
                    (eqToHom (M.actR_assoc n.obj Y.obj A)))))) := by
            rw [h4, MS.comp_assoc]
      _ = MS.comp (MS.comp (eqToHom (M.act_mid A m.obj X.obj).symm)
            (MS.comp (M.actRHom (m.braid.iso A).hom (CS.id X.obj))
              (MS.comp (eqToHom (M.actR_assoc m.obj A X.obj).symm)
                (MS.comp (M.actRHom (MS.id m.obj) (zIso X A).hom)
                  (eqToHom (M.actR_assoc m.obj X.obj A))))))
            (M.actRHom (M.actRHom g.mor f.mor) (CS.id A)) := by
            rw [h5, MS.comp_assoc, MS.comp_assoc, MS.comp_assoc, MS.comp_assoc]

/-! ### Object-level coherence laws for `Z(C)` and `Z_C(M)` -/

private theorem actLObj_unit {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (m : RelCenterObj M) : actLObj M (zcUnit C) m = m := by
  apply relCenterObj_ext (M.actL_unit m.obj)
  intro A
  dsimp only [actLObj, actLIso, zIso, zcUnit, isoComp, isoEqToHom, isoActL, isoId]
  erw [actL_eqToHom_left]
  have hu := M.actLHom_unit (m.braid.iso A).hom
  have h1 : MS.comp (M.actLHom (CS.id C.unit) (m.braid.iso A).hom)
      (MS.comp (eqToHom (M.act_mid C.unit m.obj A).symm)
        (eqToHom (congrArg (fun x => M.actR x A) (M.actL_unit m.obj)))) =
      MS.comp (eqToHom (M.actL_unit (M.actL A m.obj))) (m.braid.iso A).hom := by
    rw [eqToHom_trans]
    exact hu
  simp only [MS.comp_assoc]
  rw [h1]
  simp only [eqToHom_comp_assoc]

private theorem zc_unit_right {CS : SmallCat} (C : StrictMonOn CS)
    (X : RelCenterObj (regBimod C)) : actLObj (regBimod C) X (zcUnit C) = X := by
  apply relCenterObj_ext (C.unit_right X.obj)
  intro A
  change CS.comp (CS.comp (eqToHom (C.tensor_assoc A X.obj C.unit).symm)
        (CS.comp (C.tensorHom (zIso X A).hom (CS.id C.unit))
          (CS.comp (eqToHom (C.tensor_assoc X.obj A C.unit))
            (CS.comp (C.tensorHom (CS.id X.obj) (eqToHom ((C.unit_right A).trans (C.unit_left A).symm)))
              (eqToHom (C.tensor_assoc X.obj C.unit A).symm)))))
        (eqToHom (congrArg (fun m => C.tensorObj m A) (C.unit_right X.obj))) =
      CS.comp (eqToHom (congrArg (C.tensorObj A) (C.unit_right X.obj))) (zIso X A).hom
  rw [tensor_eqToHom_right]
  have hu := C.tensorHom_unit_right (zIso X A).hom
  simp only [CS.comp_assoc, eqToHom_trans]
  have h1 : CS.comp (C.tensorHom (zIso X A).hom (CS.id C.unit))
      (eqToHom ((C.tensor_assoc X.obj A C.unit).trans
        ((congrArg (C.tensorObj X.obj) ((C.unit_right A).trans (C.unit_left A).symm)).trans
          ((C.tensor_assoc X.obj C.unit A).symm.trans
            (congrArg (fun m => C.tensorObj m A) (C.unit_right X.obj)))))) =
      CS.comp (eqToHom (C.unit_right (C.tensorObj A X.obj))) (zIso X A).hom := hu
  rw [h1, ← CS.comp_assoc, eqToHom_trans]

private theorem actRObj_unit {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (m : RelCenterObj M) : actRObj M m (zcUnit C) = m := by
  apply relCenterObj_ext (M.actR_unit m.obj)
  intro A
  dsimp only [actRObj, actRIso, zIso, zcUnit, isoComp, isoEqToHom, isoActR, isoId]
  erw [actR_eqToHom_right]
  have hu := M.actRHom_unit (m.braid.iso A).hom
  simp only [MS.comp_assoc, eqToHom_trans]
  have h1 : MS.comp (M.actRHom (m.braid.iso A).hom (CS.id C.unit))
      (eqToHom ((M.actR_assoc m.obj A C.unit).symm.trans
        ((congrArg (M.actR m.obj) ((C.unit_right A).trans (C.unit_left A).symm)).trans
          ((M.actR_assoc m.obj C.unit A).trans
            (congrArg (fun x => M.actR x A) (M.actR_unit m.obj)))))) =
      MS.comp (eqToHom (M.actR_unit (M.actL A m.obj))) (m.braid.iso A).hom := hu
  erw [eqToHom_trans, h1, eqToHom_comp_assoc]

private theorem actLObj_assoc {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (X Y : RelCenterObj (regBimod C)) (m : RelCenterObj M) :
    actLObj M (actLObj (regBimod C) X Y) m = actLObj M X (actLObj M Y m) := by
  apply relCenterObj_ext (M.actL_assoc X.obj Y.obj m.obj)
  intro A
  change MS.comp (MS.comp (eqToHom (M.actL_assoc A (C.tensorObj X.obj Y.obj) m.obj).symm)
        (MS.comp (M.actLHom
            (CS.comp (eqToHom (C.tensor_assoc A X.obj Y.obj).symm)
              (CS.comp (C.tensorHom (zIso X A).hom (CS.id Y.obj))
                (CS.comp (eqToHom (C.tensor_assoc X.obj A Y.obj))
                  (CS.comp (C.tensorHom (CS.id X.obj) (zIso Y A).hom)
                    (eqToHom (C.tensor_assoc X.obj Y.obj A).symm)))))
            (MS.id m.obj))
          (MS.comp (eqToHom (M.actL_assoc (C.tensorObj X.obj Y.obj) A m.obj))
            (MS.comp (M.actLHom (CS.id (C.tensorObj X.obj Y.obj)) (m.braid.iso A).hom)
              (eqToHom (M.act_mid (C.tensorObj X.obj Y.obj) m.obj A).symm)))))
        (eqToHom (congrArg (fun z => M.actR z A) (M.actL_assoc X.obj Y.obj m.obj))) =
      MS.comp (eqToHom (congrArg (M.actL A) (M.actL_assoc X.obj Y.obj m.obj)))
        (MS.comp (eqToHom (M.actL_assoc A X.obj (M.actL Y.obj m.obj)).symm)
          (MS.comp (M.actLHom (zIso X A).hom (MS.id (M.actL Y.obj m.obj)))
            (MS.comp (eqToHom (M.actL_assoc X.obj A (M.actL Y.obj m.obj)))
              (MS.comp (M.actLHom (CS.id X.obj)
                  (MS.comp (eqToHom (M.actL_assoc A Y.obj m.obj).symm)
                    (MS.comp (M.actLHom (zIso Y A).hom (MS.id m.obj))
                      (MS.comp (eqToHom (M.actL_assoc Y.obj A m.obj))
                        (MS.comp (M.actLHom (CS.id Y.obj) (m.braid.iso A).hom)
                          (eqToHom (M.act_mid Y.obj m.obj A).symm))))))
                (eqToHom (M.act_mid X.obj (M.actL Y.obj m.obj) A).symm)))))
  have hLcomp : ∀ {u v w : CS.Obj} (f : CS.Hom u v) (g : CS.Hom v w),
      M.actLHom (CS.comp f g) (MS.id m.obj) =
        MS.comp (M.actLHom f (MS.id m.obj)) (M.actLHom g (MS.id m.obj)) := by
    intro u v w f g; rw [← M.actL_comp, MS.id_comp]
  have hRcomp : ∀ {u v w : MS.Obj} (f : MS.Hom u v) (g : MS.Hom v w),
      M.actLHom (CS.id X.obj) (MS.comp f g) =
        MS.comp (M.actLHom (CS.id X.obj) f) (M.actLHom (CS.id X.obj) g) := by
    intro u v w f g; rw [← M.actL_comp, CS.id_comp]
  have h1 : M.actLHom (C.tensorHom (zIso X A).hom (CS.id Y.obj)) (MS.id m.obj) =
      MS.comp (eqToHom (M.actL_assoc (C.tensorObj A X.obj) Y.obj m.obj))
        (MS.comp (M.actLHom (zIso X A).hom (MS.id (M.actL Y.obj m.obj)))
          (eqToHom (M.actL_assoc (C.tensorObj X.obj A) Y.obj m.obj).symm)) := by
    have ha := M.actLHom_assoc (zIso X A).hom (CS.id Y.obj) (MS.id m.obj)
    rw [M.actL_id] at ha
    apply comp_cancel_right_eqToHom (M.actL_assoc (C.tensorObj X.obj A) Y.obj m.obj)
    rw [ha, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
  have h2 : M.actLHom (C.tensorHom (CS.id X.obj) (zIso Y A).hom) (MS.id m.obj) =
      MS.comp (eqToHom (M.actL_assoc X.obj (C.tensorObj A Y.obj) m.obj))
        (MS.comp (M.actLHom (CS.id X.obj) (M.actLHom (zIso Y A).hom (MS.id m.obj)))
          (eqToHom (M.actL_assoc X.obj (C.tensorObj Y.obj A) m.obj).symm)) := by
    apply comp_cancel_right_eqToHom (M.actL_assoc X.obj (C.tensorObj Y.obj A) m.obj)
    rw [M.actLHom_assoc, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
  have h3 : M.actLHom (CS.id (C.tensorObj X.obj Y.obj)) (m.braid.iso A).hom =
      MS.comp (eqToHom (M.actL_assoc X.obj Y.obj (M.actL A m.obj)))
        (MS.comp (M.actLHom (CS.id X.obj) (M.actLHom (CS.id Y.obj) (m.braid.iso A).hom))
          (eqToHom (M.actL_assoc X.obj Y.obj (M.actR m.obj A)).symm)) := by
    have ha := M.actLHom_assoc (CS.id X.obj) (CS.id Y.obj) (m.braid.iso A).hom
    rw [C.tensor_id] at ha
    apply comp_cancel_right_eqToHom (M.actL_assoc X.obj Y.obj (M.actR m.obj A))
    rw [ha, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
  simp only [hLcomp, hRcomp, actL_eqToHom_left, actL_eqToHom_right, h1, h2, h3,
      MS.comp_assoc, eqToHom_comp_assoc, eqToHom_trans]

private theorem actRObj_assoc {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (m : RelCenterObj M) (X Y : RelCenterObj (regBimod C)) :
    actRObj M m (actLObj (regBimod C) X Y) = actRObj M (actRObj M m X) Y := by
  apply relCenterObj_ext (M.actR_assoc m.obj X.obj Y.obj)
  intro A
  change MS.comp (MS.comp (eqToHom (M.act_mid A m.obj (C.tensorObj X.obj Y.obj)).symm)
        (MS.comp (M.actRHom (m.braid.iso A).hom (CS.id (C.tensorObj X.obj Y.obj)))
          (MS.comp (eqToHom (M.actR_assoc m.obj A (C.tensorObj X.obj Y.obj)).symm)
            (MS.comp (M.actRHom (MS.id m.obj)
                (CS.comp (eqToHom (C.tensor_assoc A X.obj Y.obj).symm)
                  (CS.comp (C.tensorHom (zIso X A).hom (CS.id Y.obj))
                    (CS.comp (eqToHom (C.tensor_assoc X.obj A Y.obj))
                      (CS.comp (C.tensorHom (CS.id X.obj) (zIso Y A).hom)
                        (eqToHom (C.tensor_assoc X.obj Y.obj A).symm))))))
              (eqToHom (M.actR_assoc m.obj (C.tensorObj X.obj Y.obj) A))))))
        (eqToHom (congrArg (fun z => M.actR z A) (M.actR_assoc m.obj X.obj Y.obj))) =
      MS.comp (eqToHom (congrArg (M.actL A) (M.actR_assoc m.obj X.obj Y.obj)))
        (MS.comp (eqToHom (M.act_mid A (M.actR m.obj X.obj) Y.obj).symm)
          (MS.comp (M.actRHom
              (MS.comp (eqToHom (M.act_mid A m.obj X.obj).symm)
                (MS.comp (M.actRHom (m.braid.iso A).hom (CS.id X.obj))
                  (MS.comp (eqToHom (M.actR_assoc m.obj A X.obj).symm)
                    (MS.comp (M.actRHom (MS.id m.obj) (zIso X A).hom)
                      (eqToHom (M.actR_assoc m.obj X.obj A))))))
              (CS.id Y.obj))
            (MS.comp (eqToHom (M.actR_assoc (M.actR m.obj X.obj) A Y.obj).symm)
              (MS.comp (M.actRHom (MS.id (M.actR m.obj X.obj)) (zIso Y A).hom)
                (eqToHom (M.actR_assoc (M.actR m.obj X.obj) Y.obj A))))))
  have hR1 : ∀ {u v w : CS.Obj} (f : CS.Hom u v) (g : CS.Hom v w),
      M.actRHom (MS.id m.obj) (CS.comp f g) =
        MS.comp (M.actRHom (MS.id m.obj) f) (M.actRHom (MS.id m.obj) g) := by
    intro u v w f g; rw [← M.actR_comp, MS.id_comp]
  have hR2 : ∀ {u v w : MS.Obj} (f : MS.Hom u v) (g : MS.Hom v w),
      M.actRHom (MS.comp f g) (CS.id Y.obj) =
        MS.comp (M.actRHom f (CS.id Y.obj)) (M.actRHom g (CS.id Y.obj)) := by
    intro u v w f g; rw [← M.actR_comp, CS.id_comp]
  have h1 : M.actRHom (m.braid.iso A).hom (CS.id (C.tensorObj X.obj Y.obj)) =
      MS.comp (eqToHom (M.actR_assoc (M.actL A m.obj) X.obj Y.obj))
        (MS.comp (M.actRHom (M.actRHom (m.braid.iso A).hom (CS.id X.obj)) (CS.id Y.obj))
          (eqToHom (M.actR_assoc (M.actR m.obj A) X.obj Y.obj).symm)) := by
    have ha := M.actRHom_assoc (m.braid.iso A).hom (CS.id X.obj) (CS.id Y.obj)
    rw [C.tensor_id] at ha
    apply comp_cancel_right_eqToHom (M.actR_assoc (M.actR m.obj A) X.obj Y.obj)
    rw [ha, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
  have h2 : M.actRHom (MS.id m.obj) (C.tensorHom (zIso X A).hom (CS.id Y.obj)) =
      MS.comp (eqToHom (M.actR_assoc m.obj (C.tensorObj A X.obj) Y.obj))
        (MS.comp (M.actRHom (M.actRHom (MS.id m.obj) (zIso X A).hom) (CS.id Y.obj))
          (eqToHom (M.actR_assoc m.obj (C.tensorObj X.obj A) Y.obj).symm)) := by
    apply comp_cancel_right_eqToHom (M.actR_assoc m.obj (C.tensorObj X.obj A) Y.obj)
    rw [M.actRHom_assoc, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
  have h3 : M.actRHom (MS.id m.obj) (C.tensorHom (CS.id X.obj) (zIso Y A).hom) =
      MS.comp (eqToHom (M.actR_assoc m.obj X.obj (C.tensorObj A Y.obj)))
        (MS.comp (M.actRHom (MS.id (M.actR m.obj X.obj)) (zIso Y A).hom)
          (eqToHom (M.actR_assoc m.obj X.obj (C.tensorObj Y.obj A)).symm)) := by
    have ha := M.actRHom_assoc (MS.id m.obj) (CS.id X.obj) (zIso Y A).hom
    rw [M.actR_id] at ha
    apply comp_cancel_right_eqToHom (M.actR_assoc m.obj X.obj (C.tensorObj Y.obj A))
    rw [ha, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
  simp only [hR1, hR2, actR_eqToHom_left, actR_eqToHom_right, h1, h2, h3,
      MS.comp_assoc, eqToHom_comp_assoc, eqToHom_trans]

private theorem actObj_mid {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS)
    (X : RelCenterObj (regBimod C)) (m : RelCenterObj M) (Y : RelCenterObj (regBimod C)) :
    actRObj M (actLObj M X m) Y = actLObj M X (actRObj M m Y) := by
  apply relCenterObj_ext (M.act_mid X.obj m.obj Y.obj)
  intro A
  dsimp only [actRObj, actLObj, actRIso, actLIso, isoComp, isoEqToHom, isoActR, isoActL, isoId]
  have hRcomp : ∀ {u v w : MS.Obj} (f : MS.Hom u v) (g : MS.Hom v w),
      M.actRHom (MS.comp f g) (CS.id Y.obj) =
        MS.comp (M.actRHom f (CS.id Y.obj)) (M.actRHom g (CS.id Y.obj)) := by
    intro u v w f g; rw [← M.actR_comp, CS.id_comp]
  have hLcomp : ∀ {u v w : MS.Obj} (f : MS.Hom u v) (g : MS.Hom v w),
      M.actLHom (CS.id X.obj) (MS.comp f g) =
        MS.comp (M.actLHom (CS.id X.obj) f) (M.actLHom (CS.id X.obj) g) := by
    intro u v w f g; rw [← M.actL_comp, CS.id_comp]
  have h1 : M.actRHom (M.actLHom (zIso X A).hom (MS.id m.obj)) (CS.id Y.obj) =
      MS.comp (eqToHom (M.act_mid (C.tensorObj A X.obj) m.obj Y.obj))
        (MS.comp (M.actLHom (zIso X A).hom (MS.id (M.actR m.obj Y.obj)))
          (eqToHom (M.act_mid (C.tensorObj X.obj A) m.obj Y.obj).symm)) := by
    have hm := M.act_mid_hom (zIso X A).hom (MS.id m.obj) (CS.id Y.obj)
    rw [M.actR_id] at hm
    apply comp_cancel_right_eqToHom (M.act_mid (C.tensorObj X.obj A) m.obj Y.obj)
    rw [hm, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
  have h2 : M.actRHom (M.actLHom (CS.id X.obj) (m.braid.iso A).hom) (CS.id Y.obj) =
      MS.comp (eqToHom (M.act_mid X.obj (M.actL A m.obj) Y.obj))
        (MS.comp (M.actLHom (CS.id X.obj) (M.actRHom (m.braid.iso A).hom (CS.id Y.obj)))
          (eqToHom (M.act_mid X.obj (M.actR m.obj A) Y.obj).symm)) := by
    apply comp_cancel_right_eqToHom (M.act_mid X.obj (M.actR m.obj A) Y.obj)
    rw [M.act_mid_hom, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
  have h3 : M.actRHom (MS.id (M.actL X.obj m.obj)) (zIso Y A).hom =
      MS.comp (eqToHom (M.act_mid X.obj m.obj (C.tensorObj A Y.obj)))
        (MS.comp (M.actLHom (CS.id X.obj) (M.actRHom (MS.id m.obj) (zIso Y A).hom))
          (eqToHom (M.act_mid X.obj m.obj (C.tensorObj Y.obj A)).symm)) := by
    have hm := M.act_mid_hom (CS.id X.obj) (MS.id m.obj) (zIso Y A).hom
    rw [M.actL_id] at hm
    apply comp_cancel_right_eqToHom (M.act_mid X.obj m.obj (C.tensorObj Y.obj A))
    rw [hm, MS.comp_assoc, MS.comp_assoc, eqToHom_comp_symm, MS.comp_id]
  simp only [hRcomp, hLcomp, actR_eqToHom_left, actL_eqToHom_right, h1, h2, h3,
      MS.comp_assoc, eqToHom_comp_assoc, eqToHom_trans]
  erw [eqToHom_trans, eqToHom_comp_assoc]

/-! ### `StrictMonOn (relCenterCat (regBimod C))` and `BimodOn ZC (relCenterCat M)` -/

private def drinfeldCenterMon {CS : SmallCat} (C : StrictMonOn CS) :
    StrictMonOn (relCenterCat (regBimod C)) where
  tensorObj := actLObj (regBimod C)
  tensorHom := actLHomZ (regBimod C)
  unit := zcUnit C
  tensor_id X Y := relCenterHom_ext (C.tensor_id X.obj Y.obj)
  tensor_comp f1 g1 f2 g2 := relCenterHom_ext (C.tensor_comp f1.mor g1.mor f2.mor g2.mor)
  tensor_assoc := actLObj_assoc (regBimod C)
  unit_left := actLObj_unit (regBimod C)
  unit_right := zc_unit_right C
  tensorHom_assoc f1 f2 f3 := by
    apply relCenterHom_ext
    change CS.comp (C.tensorHom (C.tensorHom f1.mor f2.mor) f3.mor)
        (eqToHom (C := relCenterCat (regBimod C)) (actLObj_assoc (regBimod C) _ _ _)).mor =
      CS.comp (eqToHom (C := relCenterCat (regBimod C)) (actLObj_assoc (regBimod C) _ _ _)).mor
        (C.tensorHom f1.mor (C.tensorHom f2.mor f3.mor))
    erw [eqToHom_relCenter, eqToHom_relCenter]
    exact C.tensorHom_assoc f1.mor f2.mor f3.mor
  tensorHom_unit_left f := by
    apply relCenterHom_ext
    change CS.comp (C.tensorHom (CS.id C.unit) f.mor)
        (eqToHom (C := relCenterCat (regBimod C)) (actLObj_unit (regBimod C) _)).mor =
      CS.comp (eqToHom (C := relCenterCat (regBimod C)) (actLObj_unit (regBimod C) _)).mor f.mor
    erw [eqToHom_relCenter, eqToHom_relCenter]
    exact C.tensorHom_unit_left f.mor
  tensorHom_unit_right f := by
    apply relCenterHom_ext
    change CS.comp (C.tensorHom f.mor (CS.id C.unit))
        (eqToHom (C := relCenterCat (regBimod C)) (zc_unit_right C _)).mor =
      CS.comp (eqToHom (C := relCenterCat (regBimod C)) (zc_unit_right C _)).mor f.mor
    erw [eqToHom_relCenter, eqToHom_relCenter]
    exact C.tensorHom_unit_right f.mor

private def relCenterBimod {CS MS : SmallCat} {C : StrictMonOn CS} (M : BimodOn C MS) :
    BimodOn (drinfeldCenterMon C) (relCenterCat M) where
  actL := actLObj M
  actR := actRObj M
  actLHom := actLHomZ M
  actRHom := actRHomZ M
  actL_id X m := relCenterHom_ext (M.actL_id X.obj m.obj)
  actR_id m X := relCenterHom_ext (M.actR_id m.obj X.obj)
  actL_comp f1 f2 g1 g2 := relCenterHom_ext (M.actL_comp f1.mor f2.mor g1.mor g2.mor)
  actR_comp g1 g2 f1 f2 := relCenterHom_ext (M.actR_comp g1.mor g2.mor f1.mor f2.mor)
  actL_unit := actLObj_unit M
  actR_unit := actRObj_unit M
  actL_assoc := actLObj_assoc M
  actR_assoc := actRObj_assoc M
  act_mid := actObj_mid M
  actLHom_unit g := by
    apply relCenterHom_ext
    change MS.comp (M.actLHom (CS.id C.unit) g.mor)
        (eqToHom (C := relCenterCat M) (actLObj_unit M _)).mor =
      MS.comp (eqToHom (C := relCenterCat M) (actLObj_unit M _)).mor g.mor
    erw [eqToHom_relCenter, eqToHom_relCenter]
    exact M.actLHom_unit g.mor
  actRHom_unit g := by
    apply relCenterHom_ext
    change MS.comp (M.actRHom g.mor (CS.id C.unit))
        (eqToHom (C := relCenterCat M) (actRObj_unit M _)).mor =
      MS.comp (eqToHom (C := relCenterCat M) (actRObj_unit M _)).mor g.mor
    erw [eqToHom_relCenter, eqToHom_relCenter]
    exact M.actRHom_unit g.mor
  actLHom_assoc f1 f2 g := by
    apply relCenterHom_ext
    change MS.comp (M.actLHom (C.tensorHom f1.mor f2.mor) g.mor)
        (eqToHom (C := relCenterCat M) (actLObj_assoc M _ _ _)).mor =
      MS.comp (eqToHom (C := relCenterCat M) (actLObj_assoc M _ _ _)).mor
        (M.actLHom f1.mor (M.actLHom f2.mor g.mor))
    erw [eqToHom_relCenter, eqToHom_relCenter]
    exact M.actLHom_assoc f1.mor f2.mor g.mor
  actRHom_assoc g f1 f2 := by
    apply relCenterHom_ext
    change MS.comp (M.actRHom g.mor (C.tensorHom f1.mor f2.mor))
        (eqToHom (C := relCenterCat M) (actRObj_assoc M _ _ _)).mor =
      MS.comp (eqToHom (C := relCenterCat M) (actRObj_assoc M _ _ _)).mor
        (M.actRHom (M.actRHom g.mor f1.mor) f2.mor)
    erw [eqToHom_relCenter, eqToHom_relCenter]
    exact M.actRHom_assoc g.mor f1.mor f2.mor
  act_mid_hom f1 g f2 := by
    apply relCenterHom_ext
    change MS.comp (M.actRHom (M.actLHom f1.mor g.mor) f2.mor)
        (eqToHom (C := relCenterCat M) (actObj_mid M _ _ _)).mor =
      MS.comp (eqToHom (C := relCenterCat M) (actObj_mid M _ _ _)).mor
        (M.actLHom f1.mor (M.actRHom g.mor f2.mor))
    erw [eqToHom_relCenter, eqToHom_relCenter]
    exact M.act_mid_hom f1.mor g.mor f2.mor

/-! ### Canonical lift of a `C`-balanced functor `F` to `Z(C)`-balanced `FZ` -/

private def liftIso {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS}
    {M1 : BimodOn C M1S} {M2 : BimodOn C M2S} {N : BimodOn C NS}
    (F : BalancedBimodFunctor M1 M2 N)
    (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) (A : CS.Obj) :
    CatIso NS (N.actL A (F.functor.obj (x1.obj, x2.obj)))
      (N.actR (F.functor.obj (x1.obj, x2.obj)) A) :=
  isoComp (isoEqToHom (F.actL_obj A x1.obj x2.obj))
    (isoComp (isoMap F.functor (isoProd (x1.braid.iso A) (isoId M2S x2.obj)))
      (isoComp (F.bal x1.obj A x2.obj)
        (isoComp (isoMap F.functor (isoProd (isoId M1S x1.obj) (x2.braid.iso A)))
          (isoEqToHom (F.actR_obj x1.obj x2.obj A).symm))))

private theorem lift_naturality {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS}
    {M1 : BimodOn C M1S} {M2 : BimodOn C M2S} {N : BimodOn C NS}
    (F : BalancedBimodFunctor M1 M2 N)
    (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) {A B : CS.Obj} (f : CS.Hom A B) :
    NS.comp (N.actLHom f (NS.id (F.functor.obj (x1.obj, x2.obj)))) (liftIso F x1 x2 B).hom =
      NS.comp (liftIso F x1 x2 A).hom (N.actRHom (NS.id (F.functor.obj (x1.obj, x2.obj))) f) := by
  dsimp only [liftIso, isoComp, isoEqToHom, isoMap, isoProd, isoId]
  have h1 : NS.comp (N.actLHom f (NS.id (F.functor.obj (x1.obj, x2.obj))))
      (eqToHom (F.actL_obj B x1.obj x2.obj)) =
      NS.comp (eqToHom (F.actL_obj A x1.obj x2.obj))
        (F.functor.map (M1.actLHom f (M1S.id x1.obj), M2S.id x2.obj)) := by
    have ha := F.actL_hom f (M1S.id x1.obj) (M2S.id x2.obj)
    rw [map_prod_id F.functor x1.obj x2.obj] at ha
    exact ha
  have h2 : NS.comp (F.functor.map (X := (M1.actL A x1.obj, x2.obj)) (Y := (M1.actL B x1.obj, x2.obj))
        (M1.actLHom f (M1S.id x1.obj), M2S.id x2.obj))
      (F.functor.map (X := (M1.actL B x1.obj, x2.obj)) (Y := (M1.actR x1.obj B, x2.obj))
        ((x1.braid.iso B).hom, M2S.id x2.obj)) =
      NS.comp (F.functor.map (X := (M1.actL A x1.obj, x2.obj)) (Y := (M1.actR x1.obj A, x2.obj))
        ((x1.braid.iso A).hom, M2S.id x2.obj))
        (F.functor.map (X := (M1.actR x1.obj A, x2.obj)) (Y := (M1.actR x1.obj B, x2.obj))
          (M1.actRHom (M1S.id x1.obj) f, M2S.id x2.obj)) := by
    rw [← map_prod_comp F.functor, ← map_prod_comp F.functor,
        x1.braid.naturality f, M2S.id_comp]
  have h3 := F.bal_nat (M1S.id x1.obj) f (M2S.id x2.obj)
  have h4 : NS.comp (F.functor.map (X := (x1.obj, M2.actL A x2.obj)) (Y := (x1.obj, M2.actL B x2.obj))
        (M1S.id x1.obj, M2.actLHom f (M2S.id x2.obj)))
      (F.functor.map (X := (x1.obj, M2.actL B x2.obj)) (Y := (x1.obj, M2.actR x2.obj B))
        (M1S.id x1.obj, (x2.braid.iso B).hom)) =
      NS.comp (F.functor.map (X := (x1.obj, M2.actL A x2.obj)) (Y := (x1.obj, M2.actR x2.obj A))
        (M1S.id x1.obj, (x2.braid.iso A).hom))
        (F.functor.map (X := (x1.obj, M2.actR x2.obj A)) (Y := (x1.obj, M2.actR x2.obj B))
          (M1S.id x1.obj, M2.actRHom (M2S.id x2.obj) f)) := by
    rw [← map_prod_comp F.functor, ← map_prod_comp F.functor,
        M1S.id_comp, x2.braid.naturality f]
  have h5 : NS.comp (F.functor.map (M1S.id x1.obj, M2.actRHom (M2S.id x2.obj) f))
      (eqToHom (F.actR_obj x1.obj x2.obj B).symm) =
      NS.comp (eqToHom (F.actR_obj x1.obj x2.obj A).symm)
        (N.actRHom (NS.id (F.functor.obj (x1.obj, x2.obj))) f) := by
    have ha := F.actR_hom (M1S.id x1.obj) (M2S.id x2.obj) f
    rw [map_prod_id F.functor x1.obj x2.obj] at ha
    exact (eqToHom_conj_move (F.actR_obj x1.obj x2.obj A) (F.actR_obj x1.obj x2.obj B) ha).symm
  exact comp5_nat h1 h2 h3 h4 h5
private theorem lift_unit_eq {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS}
    {M1 : BimodOn C M1S} {M2 : BimodOn C M2S} {N : BimodOn C NS}
    (F : BalancedBimodFunctor M1 M2 N)
    (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) :
    NS.comp (liftIso F x1 x2 C.unit).hom (eqToHom (N.actR_unit (F.functor.obj (x1.obj, x2.obj)))) =
      eqToHom (N.actL_unit (F.functor.obj (x1.obj, x2.obj))) := by
  dsimp only [liftIso, isoComp, isoEqToHom, isoMap, isoProd, isoId]
  have h2 : NS.comp (F.functor.map (M1S.id x1.obj, (x2.braid.iso C.unit).hom))
      (NS.comp (eqToHom (F.actR_obj x1.obj x2.obj C.unit).symm)
        (eqToHom (N.actR_unit (F.functor.obj (x1.obj, x2.obj))))) =
      eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y)) (M2.actL_unit x2.obj)) := by
    rw [eqToHom_trans]
    have hR : eqToHom ((F.actR_obj x1.obj x2.obj C.unit).symm.trans
        (N.actR_unit (F.functor.obj (x1.obj, x2.obj)))) =
        F.functor.map (M1S.id x1.obj, eqToHom (M2.actR_unit x2.obj)) := by
      rw [map_eqToHom_right]
    rw [hR, ← map_prod_comp F.functor, M1S.id_comp, x2.braid.unit_eq, map_eqToHom_right]
  have h1 : NS.comp (F.functor.map ((x1.braid.iso C.unit).hom, M2S.id x2.obj))
      (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.actR_unit x1.obj))) =
      eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.actL_unit x1.obj)) := by
    rw [← map_eqToHom_left F.functor (M1.actR_unit x1.obj) x2.obj,
        ← map_prod_comp F.functor, x1.braid.unit_eq, M2S.id_comp, map_eqToHom_left]
  rw [NS.comp_assoc, NS.comp_assoc, NS.comp_assoc, NS.comp_assoc, h2,
      F.bal_unit x1.obj x2.obj, h1, eqToHom_trans]

private theorem lift_hexagon {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS}
    {M1 : BimodOn C M1S} {M2 : BimodOn C M2S} {N : BimodOn C NS}
    (F : BalancedBimodFunctor M1 M2 N)
    (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) (A B : CS.Obj) :
    NS.comp (liftIso F x1 x2 (C.tensorObj A B)).hom
        (eqToHom (N.actR_assoc (F.functor.obj (x1.obj, x2.obj)) A B)) =
      NS.comp (eqToHom (N.actL_assoc A B (F.functor.obj (x1.obj, x2.obj))))
        (NS.comp (N.actLHom (CS.id A) (liftIso F x1 x2 B).hom)
          (NS.comp (eqToHom (N.act_mid A (F.functor.obj (x1.obj, x2.obj)) B).symm)
            (N.actRHom (liftIso F x1 x2 A).hom (CS.id B)))) := by
  dsimp only [liftIso, isoComp, isoEqToHom, isoMap, isoProd, isoId]
  have hF1 : ∀ {u v w : M1S.Obj} (f : M1S.Hom u v) (g : M1S.Hom v w),
      F.functor.map ((M1S.comp f g, M2S.id x2.obj) : (prodCat M1S M2S).Hom (u, x2.obj) (w, x2.obj)) =
        NS.comp (F.functor.map ((f, M2S.id x2.obj) : (prodCat M1S M2S).Hom (u, x2.obj) (v, x2.obj)))
          (F.functor.map ((g, M2S.id x2.obj) : (prodCat M1S M2S).Hom (v, x2.obj) (w, x2.obj))) := by
    intro u v w f g
    rw [← map_prod_comp F.functor, M2S.id_comp]
  have hF2 : ∀ {u v w : M2S.Obj} (f : M2S.Hom u v) (g : M2S.Hom v w),
      F.functor.map ((M1S.id x1.obj, M2S.comp f g) : (prodCat M1S M2S).Hom (x1.obj, u) (x1.obj, w)) =
        NS.comp (F.functor.map ((M1S.id x1.obj, f) : (prodCat M1S M2S).Hom (x1.obj, u) (x1.obj, v)))
          (F.functor.map ((M1S.id x1.obj, g) : (prodCat M1S M2S).Hom (x1.obj, v) (x1.obj, w))) := by
    intro u v w f g
    rw [← map_prod_comp F.functor, M1S.id_comp]
  have hx2 : NS.comp (F.functor.map (M1S.id x1.obj, (x2.braid.iso (C.tensorObj A B)).hom))
      (NS.comp (eqToHom (F.actR_obj x1.obj x2.obj (C.tensorObj A B)).symm)
        (eqToHom (N.actR_assoc (F.functor.obj (x1.obj, x2.obj)) A B))) =
      NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y)) (M2.actL_assoc A B x2.obj)))
        (NS.comp (F.functor.map (M1S.id x1.obj, M2.actLHom (CS.id A) (x2.braid.iso B).hom))
          (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y)) (M2.act_mid A x2.obj B).symm))
            (NS.comp (F.functor.map (M1S.id x1.obj, M2.actRHom (x2.braid.iso A).hom (CS.id B)))
              (eqToHom ((F.actR_obj x1.obj (M2.actR x2.obj A) B).symm.trans
                (congrArg (fun z => N.actR z B) (F.actR_obj x1.obj x2.obj A).symm)))))) := by
    rw [eqToHom_trans]
    have hR : eqToHom ((F.actR_obj x1.obj x2.obj (C.tensorObj A B)).symm.trans
        (N.actR_assoc (F.functor.obj (x1.obj, x2.obj)) A B)) =
        NS.comp (F.functor.map (M1S.id x1.obj, eqToHom (M2.actR_assoc x2.obj A B)))
          (eqToHom ((F.actR_obj x1.obj (M2.actR x2.obj A) B).symm.trans
            (congrArg (fun z => N.actR z B) (F.actR_obj x1.obj x2.obj A).symm))) := by
      rw [map_eqToHom_right, eqToHom_trans]
    rw [hR, ← NS.comp_assoc, ← hF2, x2.braid.hexagon A B]
    simp only [hF2, NS.comp_assoc]
    erw [map_eqToHom_right, map_eqToHom_right]
  have hx1 : NS.comp (F.functor.map ((x1.braid.iso (C.tensorObj A B)).hom, M2S.id x2.obj))
      (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.actR_assoc x1.obj A B))) =
      NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.actL_assoc A B x1.obj)))
        (NS.comp (F.functor.map (M1.actLHom (CS.id A) (x1.braid.iso B).hom, M2S.id x2.obj))
          (NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.act_mid A x1.obj B).symm))
            (F.functor.map (M1.actRHom (x1.braid.iso A).hom (CS.id B), M2S.id x2.obj)))) := by
    rw [← map_eqToHom_left F.functor (M1.actR_assoc x1.obj A B) x2.obj,
        ← hF1, x1.braid.hexagon A B]
    simp only [hF1]
    erw [map_eqToHom_left, map_eqToHom_left]
  have hinter : NS.comp (F.functor.map (M1.actRHom (x1.braid.iso A).hom (CS.id B), M2S.id x2.obj))
      (NS.comp (F.bal (M1.actR x1.obj A) B x2.obj).hom
        (NS.comp (F.bal x1.obj A (M2.actL B x2.obj)).hom
          (F.functor.map (M1S.id x1.obj, M2.actLHom (CS.id A) (x2.braid.iso B).hom)))) =
      NS.comp (F.bal (M1.actL A x1.obj) B x2.obj).hom
        (NS.comp (F.functor.map (X := (M1.actL A x1.obj, M2.actL B x2.obj))
            (Y := (M1.actL A x1.obj, M2.actR x2.obj B))
            (M1S.id (M1.actL A x1.obj), (x2.braid.iso B).hom))
          (NS.comp (F.functor.map (X := (M1.actL A x1.obj, M2.actR x2.obj B))
              (Y := (M1.actR x1.obj A, M2.actR x2.obj B))
              ((x1.braid.iso A).hom, M2S.id (M2.actR x2.obj B)))
            (F.bal x1.obj A (M2.actR x2.obj B)).hom)) := by
    have hb1 := F.bal_nat (x1.braid.iso A).hom (CS.id B) (M2S.id x2.obj)
    rw [M2.actL_id] at hb1
    have hb2 := F.bal_nat (M1S.id x1.obj) (CS.id A) (x2.braid.iso B).hom
    rw [M1.actR_id] at hb2
    have hswap : NS.comp (F.functor.map (X := (M1.actL A x1.obj, M2.actL B x2.obj))
          (Y := (M1.actR x1.obj A, M2.actL B x2.obj)) ((x1.braid.iso A).hom, M2S.id (M2.actL B x2.obj)))
        (F.functor.map (X := (M1.actR x1.obj A, M2.actL B x2.obj))
          (Y := (M1.actR x1.obj A, M2.actR x2.obj B)) (M1S.id (M1.actR x1.obj A), (x2.braid.iso B).hom)) =
        NS.comp (F.functor.map (X := (M1.actL A x1.obj, M2.actL B x2.obj))
          (Y := (M1.actL A x1.obj, M2.actR x2.obj B)) (M1S.id (M1.actL A x1.obj), (x2.braid.iso B).hom))
          (F.functor.map (X := (M1.actL A x1.obj, M2.actR x2.obj B))
            (Y := (M1.actR x1.obj A, M2.actR x2.obj B)) ((x1.braid.iso A).hom, M2S.id (M2.actR x2.obj B))) := by
      have hl := map_prod_comp F.functor (x1.braid.iso A).hom (M1S.id (M1.actR x1.obj A))
        (M2S.id (M2.actL B x2.obj)) (x2.braid.iso B).hom
      have hr := map_prod_comp F.functor (M1S.id (M1.actL A x1.obj)) (x1.braid.iso A).hom
        (x2.braid.iso B).hom (M2S.id (M2.actR x2.obj B))
      rw [M1S.comp_id, M2S.id_comp] at hl
      rw [M1S.id_comp, M2S.comp_id] at hr
      exact hl.symm.trans hr
    exact inter_square hb1 hb2 hswap
  have hf1 : F.functor.map (M1.actLHom (CS.id A) (x1.braid.iso B).hom, M2S.id x2.obj) =
      NS.comp (eqToHom (F.actL_obj A (M1.actL B x1.obj) x2.obj).symm)
        (NS.comp (N.actLHom (CS.id A) (F.functor.map ((x1.braid.iso B).hom, M2S.id x2.obj)))
          (eqToHom (F.actL_obj A (M1.actR x1.obj B) x2.obj))) := by
    apply comp_cancel_left_eqToHom (F.actL_obj A (M1.actL B x1.obj) x2.obj)
    rw [← NS.comp_assoc, eqToHom_symm_comp, NS.id_comp, F.actL_hom]
  have hf2 : (F.bal (M1.actL A x1.obj) B x2.obj).hom =
      NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.act_mid A x1.obj B)))
        (NS.comp (eqToHom (F.actL_obj A (M1.actR x1.obj B) x2.obj).symm)
          (NS.comp (N.actLHom (CS.id A) (F.bal x1.obj B x2.obj).hom)
            (eqToHom (F.actL_obj A x1.obj (M2.actL B x2.obj))))) := by
    apply comp_cancel_left_eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.act_mid A x1.obj B)).symm
    apply comp_cancel_left_eqToHom (F.actL_obj A (M1.actR x1.obj B) x2.obj)
    rw [← F.bal_actL A x1.obj B x2.obj]
    simp only [← NS.comp_assoc, eqToHom_symm_comp, NS.id_comp]
  have hf3 : F.functor.map (M1S.id (M1.actL A x1.obj), (x2.braid.iso B).hom) =
      NS.comp (eqToHom (F.actL_obj A x1.obj (M2.actL B x2.obj)).symm)
        (NS.comp (N.actLHom (CS.id A) (F.functor.map (M1S.id x1.obj, (x2.braid.iso B).hom)))
          (eqToHom (F.actL_obj A x1.obj (M2.actR x2.obj B)))) := by
    have ha := F.actL_hom (CS.id A) (M1S.id x1.obj) (x2.braid.iso B).hom
    rw [M1.actL_id] at ha
    apply comp_cancel_left_eqToHom (F.actL_obj A x1.obj (M2.actL B x2.obj))
    rw [← NS.comp_assoc, eqToHom_symm_comp, NS.id_comp, ha]
  have hf4 : F.functor.map ((x1.braid.iso A).hom, M2S.id (M2.actR x2.obj B)) =
      NS.comp (eqToHom (F.actR_obj (M1.actL A x1.obj) x2.obj B).symm)
        (NS.comp (N.actRHom (F.functor.map ((x1.braid.iso A).hom, M2S.id x2.obj)) (CS.id B))
          (eqToHom (F.actR_obj (M1.actR x1.obj A) x2.obj B))) := by
    have ha := F.actR_hom (x1.braid.iso A).hom (M2S.id x2.obj) (CS.id B)
    rw [M2.actR_id] at ha
    apply comp_cancel_left_eqToHom (F.actR_obj (M1.actL A x1.obj) x2.obj B)
    rw [← NS.comp_assoc, eqToHom_symm_comp, NS.id_comp, ha]
  have hf5 : (F.bal x1.obj A (M2.actR x2.obj B)).hom =
      NS.comp (eqToHom (F.actR_obj (M1.actR x1.obj A) x2.obj B).symm)
        (NS.comp (N.actRHom (F.bal x1.obj A x2.obj).hom (CS.id B))
          (NS.comp (eqToHom (F.actR_obj x1.obj (M2.actL A x2.obj) B))
            (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y)) (M2.act_mid A x2.obj B))))) := by
    apply comp_cancel_left_eqToHom (F.actR_obj (M1.actR x1.obj A) x2.obj B)
    apply comp_cancel_right_eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y)) (M2.act_mid A x2.obj B)).symm
    simp only [NS.comp_assoc, eqToHom_comp_assoc, eqToHom_trans, eqToHom_self, NS.id_comp]
    rw [← F.bal_actR x1.obj A x2.obj B]
  have hf6 : F.functor.map (M1S.id x1.obj, M2.actRHom (x2.braid.iso A).hom (CS.id B)) =
      NS.comp (eqToHom (F.actR_obj x1.obj (M2.actL A x2.obj) B).symm)
        (NS.comp (N.actRHom (F.functor.map (M1S.id x1.obj, (x2.braid.iso A).hom)) (CS.id B))
          (eqToHom (F.actR_obj x1.obj (M2.actR x2.obj A) B))) := by
    apply comp_cancel_left_eqToHom (F.actR_obj x1.obj (M2.actL A x2.obj) B)
    rw [← NS.comp_assoc, eqToHom_symm_comp, NS.id_comp, F.actR_hom]
  have hLHS : NS.comp (NS.comp (eqToHom (F.actL_obj (C.tensorObj A B) x1.obj x2.obj))
        (NS.comp (F.functor.map ((x1.braid.iso (C.tensorObj A B)).hom, M2S.id x2.obj))
          (NS.comp (F.bal x1.obj (C.tensorObj A B) x2.obj).hom
            (NS.comp (F.functor.map (M1S.id x1.obj, (x2.braid.iso (C.tensorObj A B)).hom))
              (eqToHom (F.actR_obj x1.obj x2.obj (C.tensorObj A B)).symm)))))
        (eqToHom (N.actR_assoc (F.functor.obj (x1.obj, x2.obj)) A B)) =
      NS.comp (eqToHom ((F.actL_obj (C.tensorObj A B) x1.obj x2.obj).trans
          ((congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.actL_assoc A B x1.obj)).trans
            (F.actL_obj A (M1.actL B x1.obj) x2.obj).symm)))
        (NS.comp (N.actLHom (CS.id A) (F.functor.map ((x1.braid.iso B).hom, M2S.id x2.obj)))
          (NS.comp (N.actLHom (CS.id A) (F.bal x1.obj B x2.obj).hom)
            (NS.comp (N.actLHom (CS.id A) (F.functor.map (M1S.id x1.obj, (x2.braid.iso B).hom)))
              (NS.comp (eqToHom ((F.actL_obj A x1.obj (M2.actR x2.obj B)).trans
                  (F.actR_obj (M1.actL A x1.obj) x2.obj B).symm))
                (NS.comp (N.actRHom (F.functor.map ((x1.braid.iso A).hom, M2S.id x2.obj)) (CS.id B))
                  (NS.comp (N.actRHom (F.bal x1.obj A x2.obj).hom (CS.id B))
                    (NS.comp (N.actRHom (F.functor.map (M1S.id x1.obj, (x2.braid.iso A).hom)) (CS.id B))
                      (eqToHom (congrArg (fun z => N.actR z B) (F.actR_obj x1.obj x2.obj A).symm))))))))) := by
    rw [NS.comp_assoc, NS.comp_assoc, NS.comp_assoc, NS.comp_assoc, hx2]
    rw [← NS.comp_assoc (F.bal x1.obj (C.tensorObj A B) x2.obj).hom, F.bal_pentagon]
    simp only [NS.comp_assoc]
    rw [← NS.comp_assoc _ (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.actR_assoc x1.obj A B))), hx1]
    simp only [NS.comp_assoc]
    rw [← NS.comp_assoc (F.bal x1.obj A (M2.actL B x2.obj)).hom,
        ← NS.comp_assoc (F.bal (M1.actR x1.obj A) B x2.obj).hom,
        ← NS.comp_assoc _ (NS.comp (F.bal (M1.actR x1.obj A) B x2.obj).hom _),
        hinter]
    rw [hf1, hf2, hf3, hf4, hf5, hf6]
    simp only [NS.comp_assoc, eqToHom_comp_assoc, eqToHom_trans, eqToHom_self, NS.id_comp]
  have hRHS : NS.comp (eqToHom (N.actL_assoc A B (F.functor.obj (x1.obj, x2.obj))))
        (NS.comp (N.actLHom (CS.id A)
          (NS.comp (eqToHom (F.actL_obj B x1.obj x2.obj))
            (NS.comp (F.functor.map ((x1.braid.iso B).hom, M2S.id x2.obj))
              (NS.comp (F.bal x1.obj B x2.obj).hom
                (NS.comp (F.functor.map (M1S.id x1.obj, (x2.braid.iso B).hom))
                  (eqToHom (F.actR_obj x1.obj x2.obj B).symm))))))
          (NS.comp (eqToHom (N.act_mid A (F.functor.obj (x1.obj, x2.obj)) B).symm)
            (N.actRHom
              (NS.comp (eqToHom (F.actL_obj A x1.obj x2.obj))
                (NS.comp (F.functor.map ((x1.braid.iso A).hom, M2S.id x2.obj))
                  (NS.comp (F.bal x1.obj A x2.obj).hom
                    (NS.comp (F.functor.map (M1S.id x1.obj, (x2.braid.iso A).hom))
                      (eqToHom (F.actR_obj x1.obj x2.obj A).symm)))))
              (CS.id B)))) =
      NS.comp (eqToHom ((F.actL_obj (C.tensorObj A B) x1.obj x2.obj).trans
          ((congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.actL_assoc A B x1.obj)).trans
            (F.actL_obj A (M1.actL B x1.obj) x2.obj).symm)))
        (NS.comp (N.actLHom (CS.id A) (F.functor.map ((x1.braid.iso B).hom, M2S.id x2.obj)))
          (NS.comp (N.actLHom (CS.id A) (F.bal x1.obj B x2.obj).hom)
            (NS.comp (N.actLHom (CS.id A) (F.functor.map (M1S.id x1.obj, (x2.braid.iso B).hom)))
              (NS.comp (eqToHom ((F.actL_obj A x1.obj (M2.actR x2.obj B)).trans
                  (F.actR_obj (M1.actL A x1.obj) x2.obj B).symm))
                (NS.comp (N.actRHom (F.functor.map ((x1.braid.iso A).hom, M2S.id x2.obj)) (CS.id B))
                  (NS.comp (N.actRHom (F.bal x1.obj A x2.obj).hom (CS.id B))
                    (NS.comp (N.actRHom (F.functor.map (M1S.id x1.obj, (x2.braid.iso A).hom)) (CS.id B))
                      (eqToHom (congrArg (fun z => N.actR z B) (F.actR_obj x1.obj x2.obj A).symm))))))))) := by
    have hLcomp : ∀ {u v w : NS.Obj} (f : NS.Hom u v) (g : NS.Hom v w),
        N.actLHom (CS.id A) (NS.comp f g) =
          NS.comp (N.actLHom (CS.id A) f) (N.actLHom (CS.id A) g) := by
      intro u v w f g; rw [← N.actL_comp, CS.id_comp]
    have hRcomp : ∀ {u v w : NS.Obj} (f : NS.Hom u v) (g : NS.Hom v w),
        N.actRHom (NS.comp f g) (CS.id B) =
          NS.comp (N.actRHom f (CS.id B)) (N.actRHom g (CS.id B)) := by
      intro u v w f g; rw [← N.actR_comp, CS.id_comp]
    simp only [hLcomp, hRcomp, actL_eqToHom_right, actR_eqToHom_left,
        NS.comp_assoc, eqToHom_comp_assoc]
  rw [hLHS, ← hRHS]

private def liftObj {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS}
    {M1 : BimodOn C M1S} {M2 : BimodOn C M2S} {N : BimodOn C NS}
    (F : BalancedBimodFunctor M1 M2 N)
    (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) : RelCenterObj N where
  obj := F.functor.obj (x1.obj, x2.obj)
  braid :=
    { iso := liftIso F x1 x2
      naturality := lift_naturality F x1 x2
      unit_eq := lift_unit_eq F x1 x2
      hexagon := lift_hexagon F x1 x2 }

private def liftMap {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS}
    {M1 : BimodOn C M1S} {M2 : BimodOn C M2S} {N : BimodOn C NS}
    (F : BalancedBimodFunctor M1 M2 N)
    {x1 y1 : RelCenterObj M1} {x2 y2 : RelCenterObj M2}
    (f1 : RelCenterHom x1 y1) (f2 : RelCenterHom x2 y2) :
    RelCenterHom (liftObj F x1 x2) (liftObj F y1 y2) where
  mor := F.functor.map (f1.mor, f2.mor)
  comm := fun A => by
    dsimp only [liftObj, liftIso, isoComp, isoEqToHom, isoMap, isoProd, isoId]
    have h1 := F.actL_hom (CS.id A) f1.mor f2.mor
    have h2 : NS.comp (F.functor.map (X := (M1.actL A x1.obj, x2.obj)) (Y := (M1.actL A y1.obj, y2.obj))
          (M1.actLHom (CS.id A) f1.mor, f2.mor))
        (F.functor.map (X := (M1.actL A y1.obj, y2.obj)) (Y := (M1.actR y1.obj A, y2.obj))
          ((y1.braid.iso A).hom, M2S.id y2.obj)) =
        NS.comp (F.functor.map (X := (M1.actL A x1.obj, x2.obj)) (Y := (M1.actR x1.obj A, x2.obj))
          ((x1.braid.iso A).hom, M2S.id x2.obj))
          (F.functor.map (X := (M1.actR x1.obj A, x2.obj)) (Y := (M1.actR y1.obj A, y2.obj))
            (M1.actRHom f1.mor (CS.id A), f2.mor)) := by
      rw [← map_prod_comp F.functor, ← map_prod_comp F.functor,
          f1.comm A, M2S.comp_id, M2S.id_comp]
    have h3 := F.bal_nat f1.mor (CS.id A) f2.mor
    have h4 : NS.comp (F.functor.map (X := (x1.obj, M2.actL A x2.obj)) (Y := (y1.obj, M2.actL A y2.obj))
          (f1.mor, M2.actLHom (CS.id A) f2.mor))
        (F.functor.map (X := (y1.obj, M2.actL A y2.obj)) (Y := (y1.obj, M2.actR y2.obj A))
          (M1S.id y1.obj, (y2.braid.iso A).hom)) =
        NS.comp (F.functor.map (X := (x1.obj, M2.actL A x2.obj)) (Y := (x1.obj, M2.actR x2.obj A))
          (M1S.id x1.obj, (x2.braid.iso A).hom))
          (F.functor.map (X := (x1.obj, M2.actR x2.obj A)) (Y := (y1.obj, M2.actR y2.obj A))
            (f1.mor, M2.actRHom f2.mor (CS.id A))) := by
      rw [← map_prod_comp F.functor, ← map_prod_comp F.functor,
          M1S.comp_id, M1S.id_comp, f2.comm A]
    have h5 := (eqToHom_conj_move (F.actR_obj x1.obj x2.obj A) (F.actR_obj y1.obj y2.obj A)
      (F.actR_hom f1.mor f2.mor (CS.id A))).symm
    exact comp5_nat h1 h2 h3 h4 h5
private theorem liftBal_comm {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS}
    {M1 : BimodOn C M1S} {M2 : BimodOn C M2S} {N : BimodOn C NS}
    (F : BalancedBimodFunctor M1 M2 N)
    (x1 : RelCenterObj M1) (X : RelCenterObj (regBimod C)) (x2 : RelCenterObj M2) (A : CS.Obj) :
    NS.comp (N.actLHom (CS.id A) (F.bal x1.obj X.obj x2.obj).hom)
        (liftIso F x1 (actLObj M2 X x2) A).hom =
      NS.comp (liftIso F (actRObj M1 x1 X) x2 A).hom
        (N.actRHom (F.bal x1.obj X.obj x2.obj).hom (CS.id A)) := by
  dsimp only [liftIso, actRObj, actLObj, actRIso, actLIso, isoComp, isoEqToHom, isoMap, isoProd, isoId]
  have hF1 : ∀ {u v w : M1S.Obj} (f : M1S.Hom u v) (g : M1S.Hom v w),
      F.functor.map ((M1S.comp f g, M2S.id x2.obj) : (prodCat M1S M2S).Hom (u, x2.obj) (w, x2.obj)) =
        NS.comp (F.functor.map ((f, M2S.id x2.obj) : (prodCat M1S M2S).Hom (u, x2.obj) (v, x2.obj)))
          (F.functor.map ((g, M2S.id x2.obj) : (prodCat M1S M2S).Hom (v, x2.obj) (w, x2.obj))) := by
    intro u v w f g
    rw [← map_prod_comp F.functor, M2S.id_comp]
  have hF2 : ∀ {u v w : M2S.Obj} (f : M2S.Hom u v) (g : M2S.Hom v w),
      F.functor.map ((M1S.id x1.obj, M2S.comp f g) : (prodCat M1S M2S).Hom (x1.obj, u) (x1.obj, w)) =
        NS.comp (F.functor.map ((M1S.id x1.obj, f) : (prodCat M1S M2S).Hom (x1.obj, u) (x1.obj, v)))
          (F.functor.map ((M1S.id x1.obj, g) : (prodCat M1S M2S).Hom (x1.obj, v) (x1.obj, w))) := by
    intro u v w f g
    rw [← map_prod_comp F.functor, M1S.id_comp]
  simp only [hF1, hF2]
  repeat erw [map_eqToHom_left]
  repeat erw [map_eqToHom_right]
  have hcore : NS.comp (F.bal (M1.actR x1.obj A) X.obj x2.obj).hom
      (NS.comp (F.bal x1.obj A (M2.actL X.obj x2.obj)).hom
        (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
            (M2.actL_assoc A X.obj x2.obj).symm))
          (NS.comp (F.functor.map (M1S.id x1.obj, M2.actLHom (zIso X A).hom (M2S.id x2.obj)))
            (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
              (M2.actL_assoc X.obj A x2.obj)))))) =
      NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj))
          (M1.actR_assoc x1.obj A X.obj).symm))
        (NS.comp (F.functor.map (M1.actRHom (M1S.id x1.obj) (zIso X A).hom, M2S.id x2.obj))
          (NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj))
              (M1.actR_assoc x1.obj X.obj A)))
            (NS.comp (F.bal (M1.actR x1.obj X.obj) A x2.obj).hom
              (F.bal x1.obj X.obj (M2.actL A x2.obj)).hom))) := by
    have hp1 := F.bal_pentagon x1.obj A X.obj x2.obj
    have hp2 := F.bal_pentagon x1.obj X.obj A x2.obj
    have hn := F.bal_nat (M1S.id x1.obj) (zIso X A).hom (M2S.id x2.obj)
    have hp1' : NS.comp (F.bal (M1.actR x1.obj A) X.obj x2.obj).hom
        (F.bal x1.obj A (M2.actL X.obj x2.obj)).hom =
        NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj))
            (M1.actR_assoc x1.obj A X.obj).symm))
          (NS.comp (F.bal x1.obj (C.tensorObj A X.obj) x2.obj).hom
            (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
              (M2.actL_assoc A X.obj x2.obj)))) := by
      apply comp_cancel_left_eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj))
        (M1.actR_assoc x1.obj A X.obj))
      simp only [eqToHom_comp_assoc, eqToHom_self, NS.id_comp]
      exact hp1.symm
    calc
      NS.comp (F.bal (M1.actR x1.obj A) X.obj x2.obj).hom
          (NS.comp (F.bal x1.obj A (M2.actL X.obj x2.obj)).hom
            (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                (M2.actL_assoc A X.obj x2.obj).symm))
              (NS.comp (F.functor.map (M1S.id x1.obj, M2.actLHom (zIso X A).hom (M2S.id x2.obj)))
                (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                  (M2.actL_assoc X.obj A x2.obj))))))
          = NS.comp (NS.comp (F.bal (M1.actR x1.obj A) X.obj x2.obj).hom
              (F.bal x1.obj A (M2.actL X.obj x2.obj)).hom)
              (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                  (M2.actL_assoc A X.obj x2.obj).symm))
                (NS.comp (F.functor.map (M1S.id x1.obj, M2.actLHom (zIso X A).hom (M2S.id x2.obj)))
                  (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                    (M2.actL_assoc X.obj A x2.obj))))) := (NS.comp_assoc _ _ _).symm
      _ = NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj))
            (M1.actR_assoc x1.obj A X.obj).symm))
            (NS.comp (NS.comp (F.bal x1.obj (C.tensorObj A X.obj) x2.obj).hom
                (F.functor.map (M1S.id x1.obj, M2.actLHom (zIso X A).hom (M2S.id x2.obj))))
              (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                (M2.actL_assoc X.obj A x2.obj)))) := by
            rw [hp1']
            simp only [NS.comp_assoc]
            rw [← NS.comp_assoc (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
              (M2.actL_assoc A X.obj x2.obj))), eqToHom_symm_comp, NS.id_comp]
      _ = NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj))
            (M1.actR_assoc x1.obj A X.obj).symm))
            (NS.comp (F.functor.map (M1.actRHom (M1S.id x1.obj) (zIso X A).hom, M2S.id x2.obj))
              (NS.comp (F.bal x1.obj (C.tensorObj X.obj A) x2.obj).hom
                (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                  (M2.actL_assoc X.obj A x2.obj))))) := by
            rw [← hn, NS.comp_assoc]
      _ = _ := by
            rw [hp2]
  have hL := F.bal_actL A x1.obj X.obj x2.obj
  have hR := F.bal_actR x1.obj X.obj x2.obj A
  have hb1 := F.bal_nat (x1.braid.iso A).hom (CS.id X.obj) (M2S.id x2.obj)
  rw [M2.actL_id] at hb1
  have hb2 := F.bal_nat (M1S.id x1.obj) (CS.id X.obj) (x2.braid.iso A).hom
  rw [M1.actR_id] at hb2
  have hR' : NS.comp (F.bal x1.obj X.obj (M2.actR x2.obj A)).hom
      (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
          (M2.act_mid X.obj x2.obj A).symm))
        (eqToHom (F.actR_obj x1.obj (M2.actL X.obj x2.obj) A).symm)) =
      NS.comp (eqToHom (F.actR_obj (M1.actR x1.obj X.obj) x2.obj A).symm)
        (N.actRHom (F.bal x1.obj X.obj x2.obj).hom (CS.id A)) := by
    apply comp_cancel_left_eqToHom (F.actR_obj (M1.actR x1.obj X.obj) x2.obj A)
    apply comp_cancel_right_eqToHom (F.actR_obj x1.obj (M2.actL X.obj x2.obj) A)
    simp only [NS.comp_assoc, eqToHom_comp_assoc, eqToHom_self, NS.id_comp]
    rw [hR]
    erw [eqToHom_trans]
  calc
    NS.comp (N.actLHom (CS.id A) (F.bal x1.obj X.obj x2.obj).hom)
        (NS.comp (eqToHom (F.actL_obj A x1.obj (M2.actL X.obj x2.obj)))
          (NS.comp (F.functor.map ((x1.braid.iso A).hom, M2S.id (M2.actL X.obj x2.obj)))
            (NS.comp (F.bal x1.obj A (M2.actL X.obj x2.obj)).hom
              (NS.comp (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                  (M2.actL_assoc A X.obj x2.obj).symm))
                (NS.comp (F.functor.map (M1S.id x1.obj, M2.actLHom (zIso X A).hom (M2S.id x2.obj)))
                  (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                      (M2.actL_assoc X.obj A x2.obj)))
                    (NS.comp (F.functor.map (M1S.id x1.obj, M2.actLHom (CS.id X.obj) (x2.braid.iso A).hom))
                      (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                        (M2.act_mid X.obj x2.obj A).symm))))))
                (eqToHom (F.actR_obj x1.obj (M2.actL X.obj x2.obj) A).symm)))))
        = NS.comp (NS.comp (N.actLHom (CS.id A) (F.bal x1.obj X.obj x2.obj).hom)
            (eqToHom (F.actL_obj A x1.obj (M2.actL X.obj x2.obj))))
            (NS.comp (F.functor.map ((x1.braid.iso A).hom, M2S.id (M2.actL X.obj x2.obj)))
              (NS.comp (F.bal x1.obj A (M2.actL X.obj x2.obj)).hom
                (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                    (M2.actL_assoc A X.obj x2.obj).symm))
                  (NS.comp (F.functor.map (M1S.id x1.obj, M2.actLHom (zIso X A).hom (M2S.id x2.obj)))
                    (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                        (M2.actL_assoc X.obj A x2.obj)))
                      (NS.comp (F.functor.map (M1S.id x1.obj, M2.actLHom (CS.id X.obj) (x2.braid.iso A).hom))
                        (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                            (M2.act_mid X.obj x2.obj A).symm))
                          (eqToHom (F.actR_obj x1.obj (M2.actL X.obj x2.obj) A).symm)))))))) := by
          simp only [NS.comp_assoc]
    _ = NS.comp (eqToHom (F.actL_obj A (M1.actR x1.obj X.obj) x2.obj))
          (NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.act_mid A x1.obj X.obj)).symm)
            (NS.comp (NS.comp (F.bal (M1.actL A x1.obj) X.obj x2.obj).hom
                (F.functor.map ((x1.braid.iso A).hom, M2S.id (M2.actL X.obj x2.obj))))
              (NS.comp (F.bal x1.obj A (M2.actL X.obj x2.obj)).hom
                (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                    (M2.actL_assoc A X.obj x2.obj).symm))
                  (NS.comp (F.functor.map (M1S.id x1.obj, M2.actLHom (zIso X A).hom (M2S.id x2.obj)))
                    (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                        (M2.actL_assoc X.obj A x2.obj)))
                      (NS.comp (F.functor.map (M1S.id x1.obj, M2.actLHom (CS.id X.obj) (x2.braid.iso A).hom))
                        (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                            (M2.act_mid X.obj x2.obj A).symm))
                          (eqToHom (F.actR_obj x1.obj (M2.actL X.obj x2.obj) A).symm))))))))) := by
          rw [hL]
          simp only [NS.comp_assoc]
    _ = NS.comp (eqToHom (F.actL_obj A (M1.actR x1.obj X.obj) x2.obj))
          (NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.act_mid A x1.obj X.obj)).symm)
            (NS.comp (F.functor.map (M1.actRHom (x1.braid.iso A).hom (CS.id X.obj), M2S.id x2.obj))
              (NS.comp (NS.comp (F.bal (M1.actR x1.obj A) X.obj x2.obj).hom
                  (NS.comp (F.bal x1.obj A (M2.actL X.obj x2.obj)).hom
                    (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                        (M2.actL_assoc A X.obj x2.obj).symm))
                      (NS.comp (F.functor.map (M1S.id x1.obj, M2.actLHom (zIso X A).hom (M2S.id x2.obj)))
                        (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                          (M2.actL_assoc X.obj A x2.obj)))))))
                (NS.comp (F.functor.map (M1S.id x1.obj, M2.actLHom (CS.id X.obj) (x2.braid.iso A).hom))
                  (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                      (M2.act_mid X.obj x2.obj A).symm))
                    (eqToHom (F.actR_obj x1.obj (M2.actL X.obj x2.obj) A).symm)))))) := by
          rw [← hb1]
          simp only [NS.comp_assoc]
    _ = NS.comp (eqToHom (F.actL_obj A (M1.actR x1.obj X.obj) x2.obj))
          (NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.act_mid A x1.obj X.obj)).symm)
            (NS.comp (F.functor.map (M1.actRHom (x1.braid.iso A).hom (CS.id X.obj), M2S.id x2.obj))
              (NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj))
                  (M1.actR_assoc x1.obj A X.obj).symm))
                (NS.comp (F.functor.map (M1.actRHom (M1S.id x1.obj) (zIso X A).hom, M2S.id x2.obj))
                  (NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj))
                      (M1.actR_assoc x1.obj X.obj A)))
                    (NS.comp (F.bal (M1.actR x1.obj X.obj) A x2.obj).hom
                      (NS.comp (NS.comp (F.bal x1.obj X.obj (M2.actL A x2.obj)).hom
                          (F.functor.map (M1S.id x1.obj, M2.actLHom (CS.id X.obj) (x2.braid.iso A).hom)))
                        (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                            (M2.act_mid X.obj x2.obj A).symm))
                          (eqToHom (F.actR_obj x1.obj (M2.actL X.obj x2.obj) A).symm))))))))) := by
          rw [hcore]
          simp only [NS.comp_assoc]
    _ = NS.comp (eqToHom (F.actL_obj A (M1.actR x1.obj X.obj) x2.obj))
          (NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.act_mid A x1.obj X.obj)).symm)
            (NS.comp (F.functor.map (M1.actRHom (x1.braid.iso A).hom (CS.id X.obj), M2S.id x2.obj))
              (NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj))
                  (M1.actR_assoc x1.obj A X.obj).symm))
                (NS.comp (F.functor.map (M1.actRHom (M1S.id x1.obj) (zIso X A).hom, M2S.id x2.obj))
                  (NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj))
                      (M1.actR_assoc x1.obj X.obj A)))
                    (NS.comp (F.bal (M1.actR x1.obj X.obj) A x2.obj).hom
                      (NS.comp (F.functor.map (M1S.id (M1.actR x1.obj X.obj), (x2.braid.iso A).hom))
                        (NS.comp (F.bal x1.obj X.obj (M2.actR x2.obj A)).hom
                          (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y))
                              (M2.act_mid X.obj x2.obj A).symm))
                            (eqToHom (F.actR_obj x1.obj (M2.actL X.obj x2.obj) A).symm)))))))))) := by
          rw [← hb2]
          simp only [NS.comp_assoc]
    _ = NS.comp (NS.comp (eqToHom (F.actL_obj A (M1.actR x1.obj X.obj) x2.obj))
          (NS.comp (NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj))
              (M1.act_mid A x1.obj X.obj).symm))
            (NS.comp (F.functor.map (M1.actRHom (x1.braid.iso A).hom (CS.id X.obj), M2S.id x2.obj))
              (NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj))
                  (M1.actR_assoc x1.obj A X.obj).symm))
                (NS.comp (F.functor.map (M1.actRHom (M1S.id x1.obj) (zIso X A).hom, M2S.id x2.obj))
                  (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj))
                    (M1.actR_assoc x1.obj X.obj A)))))))
            (NS.comp (F.bal (M1.actR x1.obj X.obj) A x2.obj).hom
              (NS.comp (F.functor.map (M1S.id (M1.actR x1.obj X.obj), (x2.braid.iso A).hom))
                (eqToHom (F.actR_obj (M1.actR x1.obj X.obj) x2.obj A).symm)))))
          (N.actRHom (F.bal x1.obj X.obj x2.obj).hom (CS.id A)) := by
          rw [hR']
          simp only [NS.comp_assoc]

private def liftBal {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS}
    {M1 : BimodOn C M1S} {M2 : BimodOn C M2S} {N : BimodOn C NS}
    (F : BalancedBimodFunctor M1 M2 N)
    (x1 : RelCenterObj M1) (X : RelCenterObj (regBimod C)) (x2 : RelCenterObj M2) :
    CatIso (relCenterCat N) (liftObj F (actRObj M1 x1 X) x2) (liftObj F x1 (actLObj M2 X x2)) where
  hom :=
    { mor := (F.bal x1.obj X.obj x2.obj).hom
      comm := liftBal_comm F x1 X x2 }
  inv :=
    { mor := (F.bal x1.obj X.obj x2.obj).inv
      comm := fun A => by
        have h := liftBal_comm F x1 X x2 A
        dsimp only [liftObj] at h ⊢
        have hL_inv : NS.comp (N.actLHom (CS.id A) (F.bal x1.obj X.obj x2.obj).inv)
            (N.actLHom (CS.id A) (F.bal x1.obj X.obj x2.obj).hom) =
            NS.id (N.actL A (F.functor.obj (x1.obj, M2.actL X.obj x2.obj))) := by
          rw [← N.actL_comp, CS.id_comp, (F.bal x1.obj X.obj x2.obj).inv_hom, N.actL_id]
        have hR_inv : NS.comp (N.actRHom (F.bal x1.obj X.obj x2.obj).hom (CS.id A))
            (N.actRHom (F.bal x1.obj X.obj x2.obj).inv (CS.id A)) =
            NS.id (N.actR (F.functor.obj (M1.actR x1.obj X.obj, x2.obj)) A) := by
          rw [← N.actR_comp, CS.id_comp, (F.bal x1.obj X.obj x2.obj).hom_inv, N.actR_id]
        erw [← NS.comp_id (liftIso F (actRObj M1 x1 X) x2 A).hom, ← hR_inv,
            ← NS.comp_assoc (liftIso F (actRObj M1 x1 X) x2 A).hom, ← h,
            ← NS.comp_assoc, ← NS.comp_assoc, hL_inv, NS.id_comp]
        rfl }
  hom_inv := relCenterHom_ext (F.bal x1.obj X.obj x2.obj).hom_inv
  inv_hom := relCenterHom_ext (F.bal x1.obj X.obj x2.obj).inv_hom

private theorem lift_actL_obj {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS}
    {M1 : BimodOn C M1S} {M2 : BimodOn C M2S} {N : BimodOn C NS}
    (F : BalancedBimodFunctor M1 M2 N)
    (X : RelCenterObj (regBimod C)) (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) :
    actLObj N X (liftObj F x1 x2) = liftObj F (actLObj M1 X x1) x2 := by
  apply relCenterObj_ext (F.actL_obj X.obj x1.obj x2.obj)
  intro A
  dsimp only [actLObj, liftObj, actLIso, liftIso, isoComp, isoEqToHom, isoActL, isoMap, isoProd, isoId]
  have hLcomp : ∀ {u v w : NS.Obj} (f : NS.Hom u v) (g : NS.Hom v w),
      N.actLHom (CS.id X.obj) (NS.comp f g) =
        NS.comp (N.actLHom (CS.id X.obj) f) (N.actLHom (CS.id X.obj) g) := by
    intro u v w f g; rw [← N.actL_comp, CS.id_comp]
  have hF1 : ∀ {u v w : M1S.Obj} (f : M1S.Hom u v) (g : M1S.Hom v w),
      F.functor.map ((M1S.comp f g, M2S.id x2.obj) : (prodCat M1S M2S).Hom (u, x2.obj) (w, x2.obj)) =
        NS.comp (F.functor.map ((f, M2S.id x2.obj) : (prodCat M1S M2S).Hom (u, x2.obj) (v, x2.obj)))
          (F.functor.map ((g, M2S.id x2.obj) : (prodCat M1S M2S).Hom (v, x2.obj) (w, x2.obj))) := by
    intro u v w f g
    rw [← map_prod_comp F.functor, M2S.id_comp]
  have h1 : N.actLHom (zIso X A).hom (NS.id (F.functor.obj (x1.obj, x2.obj))) =
      NS.comp (eqToHom (F.actL_obj (C.tensorObj A X.obj) x1.obj x2.obj))
        (NS.comp (F.functor.map (M1.actLHom (zIso X A).hom (M1S.id x1.obj), M2S.id x2.obj))
          (eqToHom (F.actL_obj (C.tensorObj X.obj A) x1.obj x2.obj).symm)) := by
    have ha := F.actL_hom (zIso X A).hom (M1S.id x1.obj) (M2S.id x2.obj)
    rw [map_prod_id F.functor x1.obj x2.obj] at ha
    apply comp_cancel_right_eqToHom (F.actL_obj (C.tensorObj X.obj A) x1.obj x2.obj)
    rw [ha, NS.comp_assoc, NS.comp_assoc, eqToHom_comp_symm, NS.comp_id]
  have h2 : N.actLHom (CS.id X.obj) (F.functor.map ((x1.braid.iso A).hom, M2S.id x2.obj)) =
      NS.comp (eqToHom (F.actL_obj X.obj (M1.actL A x1.obj) x2.obj))
        (NS.comp (F.functor.map (M1.actLHom (CS.id X.obj) (x1.braid.iso A).hom, M2S.id x2.obj))
          (eqToHom (F.actL_obj X.obj (M1.actR x1.obj A) x2.obj).symm)) := by
    apply comp_cancel_right_eqToHom (F.actL_obj X.obj (M1.actR x1.obj A) x2.obj)
    rw [F.actL_hom, NS.comp_assoc, NS.comp_assoc, eqToHom_comp_symm, NS.comp_id]
  have h3 : N.actLHom (CS.id X.obj) (F.bal x1.obj A x2.obj).hom =
      NS.comp (eqToHom (F.actL_obj X.obj (M1.actR x1.obj A) x2.obj))
        (NS.comp (eqToHom (congrArg (fun x => F.functor.obj (x, x2.obj)) (M1.act_mid X.obj x1.obj A)).symm)
          (NS.comp (F.bal (M1.actL X.obj x1.obj) A x2.obj).hom
            (eqToHom (F.actL_obj X.obj x1.obj (M2.actL A x2.obj)).symm))) := by
    apply comp_cancel_right_eqToHom (F.actL_obj X.obj x1.obj (M2.actL A x2.obj))
    rw [F.bal_actL]
    simp only [NS.comp_assoc, eqToHom_comp_symm, NS.comp_id]
  have h4 : N.actLHom (CS.id X.obj) (F.functor.map (M1S.id x1.obj, (x2.braid.iso A).hom)) =
      NS.comp (eqToHom (F.actL_obj X.obj x1.obj (M2.actL A x2.obj)))
        (NS.comp (F.functor.map (M1S.id (M1.actL X.obj x1.obj), (x2.braid.iso A).hom))
          (eqToHom (F.actL_obj X.obj x1.obj (M2.actR x2.obj A)).symm)) := by
    have ha := F.actL_hom (CS.id X.obj) (M1S.id x1.obj) (x2.braid.iso A).hom
    rw [M1.actL_id] at ha
    apply comp_cancel_right_eqToHom (F.actL_obj X.obj x1.obj (M2.actR x2.obj A))
    rw [ha, NS.comp_assoc, NS.comp_assoc, eqToHom_comp_symm, NS.comp_id]
  simp only [hLcomp, hF1, actL_eqToHom_right, h1, h2, h3, h4,
      NS.comp_assoc, eqToHom_comp_assoc, eqToHom_trans, eqToHom_self, NS.id_comp]
  repeat erw [map_eqToHom_left]
  repeat erw [eqToHom_comp_assoc]
  repeat erw [eqToHom_trans]

private theorem lift_actR_obj {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS}
    {M1 : BimodOn C M1S} {M2 : BimodOn C M2S} {N : BimodOn C NS}
    (F : BalancedBimodFunctor M1 M2 N)
    (x1 : RelCenterObj M1) (x2 : RelCenterObj M2) (X : RelCenterObj (regBimod C)) :
    actRObj N (liftObj F x1 x2) X = liftObj F x1 (actRObj M2 x2 X) := by
  apply relCenterObj_ext (F.actR_obj x1.obj x2.obj X.obj)
  intro A
  dsimp only [actRObj, liftObj, actRIso, liftIso, isoComp, isoEqToHom, isoActR, isoMap, isoProd, isoId]
  have hRcomp : ∀ {u v w : NS.Obj} (f : NS.Hom u v) (g : NS.Hom v w),
      N.actRHom (NS.comp f g) (CS.id X.obj) =
        NS.comp (N.actRHom f (CS.id X.obj)) (N.actRHom g (CS.id X.obj)) := by
    intro u v w f g; rw [← N.actR_comp, CS.id_comp]
  have hF2 : ∀ {u v w : M2S.Obj} (f : M2S.Hom u v) (g : M2S.Hom v w),
      F.functor.map ((M1S.id x1.obj, M2S.comp f g) : (prodCat M1S M2S).Hom (x1.obj, u) (x1.obj, w)) =
        NS.comp (F.functor.map ((M1S.id x1.obj, f) : (prodCat M1S M2S).Hom (x1.obj, u) (x1.obj, v)))
          (F.functor.map ((M1S.id x1.obj, g) : (prodCat M1S M2S).Hom (x1.obj, v) (x1.obj, w))) := by
    intro u v w f g
    rw [← map_prod_comp F.functor, M1S.id_comp]
  have h1 : N.actRHom (F.functor.map ((x1.braid.iso A).hom, M2S.id x2.obj)) (CS.id X.obj) =
      NS.comp (eqToHom (F.actR_obj (M1.actL A x1.obj) x2.obj X.obj))
        (NS.comp (F.functor.map ((x1.braid.iso A).hom, M2S.id (M2.actR x2.obj X.obj)))
          (eqToHom (F.actR_obj (M1.actR x1.obj A) x2.obj X.obj).symm)) := by
    have ha := F.actR_hom (x1.braid.iso A).hom (M2S.id x2.obj) (CS.id X.obj)
    rw [M2.actR_id] at ha
    apply comp_cancel_right_eqToHom (F.actR_obj (M1.actR x1.obj A) x2.obj X.obj)
    rw [ha, NS.comp_assoc, NS.comp_assoc, eqToHom_comp_symm, NS.comp_id]
  have h2 : N.actRHom (F.bal x1.obj A x2.obj).hom (CS.id X.obj) =
      NS.comp (eqToHom (F.actR_obj (M1.actR x1.obj A) x2.obj X.obj))
        (NS.comp (F.bal x1.obj A (M2.actR x2.obj X.obj)).hom
          (NS.comp (eqToHom (congrArg (fun y => F.functor.obj (x1.obj, y)) (M2.act_mid A x2.obj X.obj)).symm)
            (eqToHom (F.actR_obj x1.obj (M2.actL A x2.obj) X.obj).symm))) := by
    apply comp_cancel_right_eqToHom (F.actR_obj x1.obj (M2.actL A x2.obj) X.obj)
    rw [F.bal_actR]
    simp only [NS.comp_assoc, eqToHom_comp_symm, NS.comp_id]
  have h3 : N.actRHom (F.functor.map (M1S.id x1.obj, (x2.braid.iso A).hom)) (CS.id X.obj) =
      NS.comp (eqToHom (F.actR_obj x1.obj (M2.actL A x2.obj) X.obj))
        (NS.comp (F.functor.map (M1S.id x1.obj, M2.actRHom (x2.braid.iso A).hom (CS.id X.obj)))
          (eqToHom (F.actR_obj x1.obj (M2.actR x2.obj A) X.obj).symm)) := by
    apply comp_cancel_right_eqToHom (F.actR_obj x1.obj (M2.actR x2.obj A) X.obj)
    rw [F.actR_hom, NS.comp_assoc, NS.comp_assoc, eqToHom_comp_symm, NS.comp_id]
  have h4 : N.actRHom (NS.id (F.functor.obj (x1.obj, x2.obj))) (zIso X A).hom =
      NS.comp (eqToHom (F.actR_obj x1.obj x2.obj (C.tensorObj A X.obj)))
        (NS.comp (F.functor.map (M1S.id x1.obj, M2.actRHom (M2S.id x2.obj) (zIso X A).hom))
          (eqToHom (F.actR_obj x1.obj x2.obj (C.tensorObj X.obj A)).symm)) := by
    have ha := F.actR_hom (M1S.id x1.obj) (M2S.id x2.obj) (zIso X A).hom
    rw [map_prod_id F.functor x1.obj x2.obj] at ha
    apply comp_cancel_right_eqToHom (F.actR_obj x1.obj x2.obj (C.tensorObj X.obj A))
    rw [ha, NS.comp_assoc, NS.comp_assoc, eqToHom_comp_symm, NS.comp_id]
  simp only [hRcomp, hF2, actR_eqToHom_left, h1, h2, h3, h4,
      NS.comp_assoc, eqToHom_comp_assoc, eqToHom_trans, eqToHom_self, NS.id_comp]
  repeat erw [map_eqToHom_right]
  repeat erw [eqToHom_comp_assoc]
  repeat erw [eqToHom_trans]

private def liftBalanced {CS M1S M2S NS : SmallCat} {C : StrictMonOn CS}
    {M1 : BimodOn C M1S} {M2 : BimodOn C M2S} {N : BimodOn C NS}
    (F : BalancedBimodFunctor M1 M2 N) :
    BalancedBimodFunctor (relCenterBimod M1) (relCenterBimod M2) (relCenterBimod N) where
  functor :=
    { obj := fun p => liftObj F p.1 p.2
      map := fun f => liftMap F f.1 f.2
      map_id := fun p => relCenterHom_ext (F.functor.map_id (p.1.obj, p.2.obj))
      map_comp := fun f g =>
        relCenterHom_ext (map_prod_comp F.functor f.1.mor g.1.mor f.2.mor g.2.mor) }
  bal := liftBal F
  bal_nat f1 g f2 := relCenterHom_ext (F.bal_nat f1.mor g.mor f2.mor)
  bal_unit x1 x2 := by
    apply relCenterHom_ext
    change NS.comp (F.bal x1.obj C.unit x2.obj).hom
        (eqToHom (C := relCenterCat N) (congrArg (fun y => liftObj F x1 y) (actLObj_unit M2 x2))).mor =
      (eqToHom (C := relCenterCat N) (congrArg (fun x => liftObj F x x2) (actRObj_unit M1 x1))).mor
    erw [eqToHom_relCenter, eqToHom_relCenter]
    exact F.bal_unit x1.obj x2.obj
  bal_pentagon x1 X Y x2 := by
    apply relCenterHom_ext
    change NS.comp (F.bal x1.obj (C.tensorObj X.obj Y.obj) x2.obj).hom
        (eqToHom (C := relCenterCat N) (congrArg (fun y => liftObj F x1 y) (actLObj_assoc M2 X Y x2))).mor =
      NS.comp (eqToHom (C := relCenterCat N) (congrArg (fun x => liftObj F x x2) (actRObj_assoc M1 x1 X Y))).mor
        (NS.comp (F.bal (M1.actR x1.obj X.obj) Y.obj x2.obj).hom
          (F.bal x1.obj X.obj (M2.actL Y.obj x2.obj)).hom)
    erw [eqToHom_relCenter, eqToHom_relCenter]
    exact F.bal_pentagon x1.obj X.obj Y.obj x2.obj
  actL_obj := lift_actL_obj F
  actR_obj := lift_actR_obj F
  actL_hom g f1 f2 := by
    apply relCenterHom_ext
    change NS.comp (N.actLHom g.mor (F.functor.map (f1.mor, f2.mor)))
        (eqToHom (C := relCenterCat N) (lift_actL_obj F _ _ _)).mor =
      NS.comp (eqToHom (C := relCenterCat N) (lift_actL_obj F _ _ _)).mor
        (F.functor.map (X := (M1.actL _ _, _)) (Y := (M1.actL _ _, _)) (M1.actLHom g.mor f1.mor, f2.mor))
    erw [eqToHom_relCenter, eqToHom_relCenter]
    exact F.actL_hom g.mor f1.mor f2.mor
  actR_hom f1 f2 g := by
    apply relCenterHom_ext
    change NS.comp (N.actRHom (F.functor.map (f1.mor, f2.mor)) g.mor)
        (eqToHom (C := relCenterCat N) (lift_actR_obj F _ _ _)).mor =
      NS.comp (eqToHom (C := relCenterCat N) (lift_actR_obj F _ _ _)).mor
        (F.functor.map (X := (_, M2.actR _ _)) (Y := (_, M2.actR _ _)) (f1.mor, M2.actRHom f2.mor g.mor))
    erw [eqToHom_relCenter, eqToHom_relCenter]
    exact F.actR_hom f1.mor f2.mor g.mor
  bal_actL X x1 Y x2 := by
    apply relCenterHom_ext
    change NS.comp (N.actLHom (CS.id X.obj) (F.bal x1.obj Y.obj x2.obj).hom)
        (eqToHom (C := relCenterCat N) (lift_actL_obj F X x1 (actLObj M2 Y x2))).mor =
      NS.comp (eqToHom (C := relCenterCat N) (lift_actL_obj F X (actRObj M1 x1 Y) x2)).mor
        (NS.comp (eqToHom (C := relCenterCat N) (congrArg (fun x => liftObj F x x2) (actObj_mid M1 X x1 Y)).symm).mor
          (F.bal (M1.actL X.obj x1.obj) Y.obj x2.obj).hom)
    erw [eqToHom_relCenter, eqToHom_relCenter, eqToHom_relCenter]
    exact F.bal_actL X.obj x1.obj Y.obj x2.obj
  bal_actR x1 X x2 Y := by
    apply relCenterHom_ext
    change NS.comp (N.actRHom (F.bal x1.obj X.obj x2.obj).hom (CS.id Y.obj))
        (eqToHom (C := relCenterCat N) (lift_actR_obj F x1 (actLObj M2 X x2) Y)).mor =
      NS.comp (eqToHom (C := relCenterCat N) (lift_actR_obj F (actRObj M1 x1 X) x2 Y)).mor
        (NS.comp (F.bal x1.obj X.obj (M2.actR x2.obj Y.obj)).hom
          (eqToHom (C := relCenterCat N) (congrArg (fun y => liftObj F x1 y) (actObj_mid M2 X x2 Y)).symm).mor)
    erw [eqToHom_relCenter, eqToHom_relCenter, eqToHom_relCenter]
    exact F.bal_actR x1.obj X.obj x2.obj Y.obj

/-! ### Non-degenerate witnesses on `Disc(S3)` and `Disc(Z/2Z)` -/

private def s3UnitBraid : RelHalfBraiding (regBimod discS3) S3.e where
  iso A :=
    { hom := ⟨by cases A <;> rfl⟩
      inv := ⟨by cases A <;> rfl⟩
      hom_inv := rfl
      inv_hom := rfl }
  naturality _ := rfl
  unit_eq := rfl
  hexagon _ _ := rfl

private theorem s3_s_no_braid : ¬ ∃ _ : RelHalfBraiding (regBimod discS3) S3.s, True := by
  rintro ⟨hb, _⟩
  have h : S3.mul S3.r S3.s = S3.mul S3.s S3.r := (hb.iso S3.r).hom.down
  cases h

private theorem s3RevMul_no_bal :
    ¬ HasBalancingIso (regBimod discS3) (regBimod discS3) s3RevMulFunctor := by
  intro hbal
  rcases hbal S3.e S3.r S3.s with ⟨i⟩
  have h : S3.mul S3.s (S3.mul S3.e S3.r) = S3.mul (S3.mul S3.r S3.s) S3.e := i.hom.down
  cases h

private def z2Braid (b : Bool) : RelHalfBraiding (regBimod discZ2) b where
  iso A :=
    { hom := ⟨by cases A <;> cases b <;> rfl⟩
      inv := ⟨by cases A <;> cases b <;> rfl⟩
      hom_inv := rfl
      inv_hom := rfl }
  naturality _ := rfl
  unit_eq := rfl
  hexagon _ _ := rfl

private theorem main_proof : type_of% @OMA.S_mo_285730.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro CS C
    refine ⟨drinfeldCenterMon C, fun {MS} M => relCenterBimod M, ?_, ?_, ?_⟩
    · refine ⟨rfl, fun _ _ => rfl, fun _ _ => HEq.rfl⟩
    · intro MS M X m
      exact ⟨rfl, rfl⟩
    · intro M1S M2S NS M1 M2 N F
      refine ⟨liftBalanced F, fun _ _ => rfl, fun _ _ => HEq.rfl, ?_, ?_⟩
      · intro x1 X x2
        dsimp only [liftBalanced, liftBal]
        exact HEq.rfl
      · intro DS D BZ hBZ
        exact hBZ (relCenterCat N) (relCenterBimod N) (liftBalanced F)
  · exact ⟨s3UnitBraid, trivial⟩
  · exact s3_s_no_braid
  · exact s3RevMul_no_bal
  · exact ⟨z2Braid false, trivial⟩
  · exact ⟨z2Braid true, trivial⟩

end OMA.P_mo_285730

theorem OMA.solution : type_of% @OMA.S_mo_285730.main := OMA.P_mo_285730.main_proof
