import OMAStatements.S_mo_485000

namespace OMA.P_mo_485000

open OMA.S_mo_485000

/-! ## Section 1: Extensionality and Categorical Transport Helpers -/

private theorem pshHom_ext {C : Cat} {F G : Psh C} {α β : PshHom F G}
    (h : ∀ (x : C.Obj) (s : F.obj x), α.app x s = β.app x s) : α = β := by
  cases α with
  | mk app1 nat1 =>
    cases β with
    | mk app2 nat2 =>
      have happ : app1 = app2 := funext fun x => funext fun s => h x s
      subst happ
      rfl

private theorem dayBilin_ext {M : StrictSymMonCat} {F G H : Psh M.cat}
    {α β : DayBilin M F G H}
    (h : ∀ (a b : M.cat.Obj) (x : F.obj a) (y : G.obj b), α.app a b x y = β.app a b x y) :
    α = β := by
  cases α with
  | mk app1 nl1 nr1 =>
    cases β with
    | mk app2 nl2 nr2 =>
      have happ : app1 = app2 :=
        funext fun a => funext fun b => funext fun x => funext fun y => h a b x y
      subst happ
      rfl

private def catEqToHom {C : Cat} {x y : C.Obj} (h : x = y) : C.Hom x y :=
  h ▸ C.id x

private theorem catEqToHom_comp_symm {C : Cat} {x y : C.Obj} (h : x = y) :
    C.comp (catEqToHom h) (catEqToHom h.symm) = C.id y := by
  cases h
  exact C.id_comp (C.id x)

private theorem catEqToHom_symm_comp {C : Cat} {x y : C.Obj} (h : x = y) :
    C.comp (catEqToHom h.symm) (catEqToHom h) = C.id x := by
  cases h
  exact C.id_comp (C.id x)

private theorem heq_to_eqToHom {C : Cat} {x1 x2 y1 y2 : C.Obj}
    (hx : x1 = x2) (hy : y1 = y2)
    {f : C.Hom x1 y1} {g : C.Hom x2 y2} (hfg : HEq f g) :
    C.comp (catEqToHom hy) f = C.comp g (catEqToHom hx) := by
  cases hx
  cases hy
  cases hfg
  dsimp only [catEqToHom]
  rw [C.id_comp, C.comp_id]

private theorem heq_to_eqToHom_symm {C : Cat} {x1 x2 y1 y2 : C.Obj}
    (hx : x1 = x2) (hy : y1 = y2)
    {f : C.Hom x1 y1} {g : C.Hom x2 y2} (hfg : HEq f g) :
    C.comp f (catEqToHom hx.symm) = C.comp (catEqToHom hy.symm) g := by
  cases hx
  cases hy
  cases hfg
  dsimp only [catEqToHom]
  rw [C.id_comp, C.comp_id]

private theorem tensorHom_unit_left_eq (M : StrictSymMonCat) {a1 a2 : M.cat.Obj}
    (f : M.cat.Hom a1 a2) :
    M.cat.comp (catEqToHom (M.unit_left a2)) (M.tensorHom (M.cat.id M.unit) f) =
      M.cat.comp f (catEqToHom (M.unit_left a1)) :=
  heq_to_eqToHom (M.unit_left a1) (M.unit_left a2) (M.tensorHom_unit_left f)

private theorem tensorHom_unit_left_symm_eq (M : StrictSymMonCat) {a1 a2 : M.cat.Obj}
    (f : M.cat.Hom a1 a2) :
    M.cat.comp (M.tensorHom (M.cat.id M.unit) f) (catEqToHom (M.unit_left a1).symm) =
      M.cat.comp (catEqToHom (M.unit_left a2).symm) f :=
  heq_to_eqToHom_symm (M.unit_left a1) (M.unit_left a2) (M.tensorHom_unit_left f)

private theorem tensorHom_unit_right_eq (M : StrictSymMonCat) {a1 a2 : M.cat.Obj}
    (f : M.cat.Hom a1 a2) :
    M.cat.comp (catEqToHom (M.unit_right a2)) (M.tensorHom f (M.cat.id M.unit)) =
      M.cat.comp f (catEqToHom (M.unit_right a1)) :=
  heq_to_eqToHom (M.unit_right a1) (M.unit_right a2) (M.tensorHom_unit_right f)

private theorem tensorHom_unit_right_symm_eq (M : StrictSymMonCat) {a1 a2 : M.cat.Obj}
    (f : M.cat.Hom a1 a2) :
    M.cat.comp (M.tensorHom f (M.cat.id M.unit)) (catEqToHom (M.unit_right a1).symm) =
      M.cat.comp (catEqToHom (M.unit_right a2).symm) f :=
  heq_to_eqToHom_symm (M.unit_right a1) (M.unit_right a2) (M.tensorHom_unit_right f)

private theorem tensorHom_assoc_eq (M : StrictSymMonCat) {a1 a2 b1 b2 c1 c2 : M.cat.Obj}
    (f : M.cat.Hom a1 a2) (g : M.cat.Hom b1 b2) (h : M.cat.Hom c1 c2) :
    M.cat.comp (catEqToHom (M.tensor_assoc a2 b2 c2)) (M.tensorHom (M.tensorHom f g) h) =
      M.cat.comp (M.tensorHom f (M.tensorHom g h)) (catEqToHom (M.tensor_assoc a1 b1 c1)) :=
  heq_to_eqToHom (M.tensor_assoc a1 b1 c1) (M.tensor_assoc a2 b2 c2) (M.tensorHom_assoc f g h)

private theorem tensorHom_assoc_symm_eq (M : StrictSymMonCat) {a1 a2 b1 b2 c1 c2 : M.cat.Obj}
    (f : M.cat.Hom a1 a2) (g : M.cat.Hom b1 b2) (h : M.cat.Hom c1 c2) :
    M.cat.comp (M.tensorHom (M.tensorHom f g) h) (catEqToHom (M.tensor_assoc a1 b1 c1).symm) =
      M.cat.comp (catEqToHom (M.tensor_assoc a2 b2 c2).symm) (M.tensorHom f (M.tensorHom g h)) :=
  heq_to_eqToHom_symm (M.tensor_assoc a1 b1 c1) (M.tensor_assoc a2 b2 c2) (M.tensorHom_assoc f g h)

private theorem tensorHom_comp_left_id (M : StrictSymMonCat) {a1 a2 a3 b : M.cat.Obj}
    (f2 : M.cat.Hom a2 a3) (f1 : M.cat.Hom a1 a2) :
    M.tensorHom (M.cat.comp f2 f1) (M.cat.id b) =
      M.cat.comp (M.tensorHom f2 (M.cat.id b)) (M.tensorHom f1 (M.cat.id b)) := by
  rw [← M.tensor_comp, M.cat.id_comp]

private theorem tensorHom_comp_right_id (M : StrictSymMonCat) {a b1 b2 b3 : M.cat.Obj}
    (g2 : M.cat.Hom b2 b3) (g1 : M.cat.Hom b1 b2) :
    M.tensorHom (M.cat.id a) (M.cat.comp g2 g1) =
      M.cat.comp (M.tensorHom (M.cat.id a) g2) (M.tensorHom (M.cat.id a) g1) := by
  rw [← M.tensor_comp, M.cat.id_comp]

private theorem tensorHom_interchange (M : StrictSymMonCat) {a1 a2 b1 b2 : M.cat.Obj}
    (f : M.cat.Hom a1 a2) (g : M.cat.Hom b1 b2) :
    M.cat.comp (M.tensorHom (M.cat.id a2) g) (M.tensorHom f (M.cat.id b1)) =
      M.cat.comp (M.tensorHom f (M.cat.id b2)) (M.tensorHom (M.cat.id a1) g) := by
  rw [← M.tensor_comp, ← M.tensor_comp, M.cat.id_comp, M.cat.comp_id, M.cat.comp_id, M.cat.id_comp]

/-! ## Section 2: Part 1 — Yoneda Lemma and Full Faithfulness -/

private def yonedaIso (C : Cat) (a : C.Obj) (F : Psh C) :
    TypeIso (PshHom (yonedaObj C a) F) (F.obj a) where
  toFun := fun φ => φ.app a (C.id a)
  invFun := fun s => {
    app := fun _ f => F.map f s
    nat := fun u f => F.map_comp f u s
  }
  left_inv := fun φ => by
    apply pshHom_ext
    intro x f
    have h1 : (yonedaObj C a).map f (C.id a) = f := C.id_comp f
    exact Eq.trans (φ.nat f (C.id a)).symm (congrArg (φ.app x) h1)
  right_inv := fun s => F.map_id a s

private def yonedaFullFaithful (C : Cat) (a b : C.Obj) :
    TypeIso (C.Hom a b) (PshHom (yonedaObj C a) (yonedaObj C b)) where
  toFun := yonedaHom C
  invFun := fun φ => φ.app a (C.id a)
  left_inv := fun f => C.comp_id f
  right_inv := fun φ => by
    apply pshHom_ext
    intro x g
    have h1 : (yonedaObj C a).map g (C.id a) = g := C.id_comp g
    exact Eq.trans (φ.nat g (C.id a)).symm (congrArg (φ.app x) h1)

/-! ## Section 3: Part 2 — Day Convolution Universal Property and Symmetric Monoidal Structure -/

private def dayConvUniv (M : StrictSymMonCat) (F G H : Psh M.cat) :
    TypeIso (PshHom (dayConv M F G) H) (DayBilin M F G H) where
  toFun := fun φ => {
    app := fun a b x y =>
      φ.app (M.tensorObj a b) (Quot.mk (DayRel M F G (M.tensorObj a b))
        ⟨a, b, x, y, M.cat.id (M.tensorObj a b)⟩)
    nat_left := fun {a1 a2 b} u x y => by
      have hs : (Quot.mk (DayRel M F G (M.tensorObj a1 b))
          ⟨a1, b, F.map u x, y, M.cat.id (M.tensorObj a1 b)⟩ : (dayConv M F G).obj _) =
        (dayConv M F G).map (M.tensorHom u (M.cat.id b))
          (Quot.mk (DayRel M F G (M.tensorObj a2 b))
            ⟨a2, b, x, y, M.cat.id (M.tensorObj a2 b)⟩) := by
        have hrel := Quot.sound (DayRel.step_left (M := M) (F := F) (G := G)
          u x y (M.cat.id (M.tensorObj a1 b)))
        simpa only [dayConv, M.cat.comp_id, M.cat.id_comp] using hrel
      exact Eq.trans (congrArg (φ.app (M.tensorObj a1 b)) hs)
        (φ.nat (M.tensorHom u (M.cat.id b))
          (Quot.mk (DayRel M F G (M.tensorObj a2 b))
            ⟨a2, b, x, y, M.cat.id (M.tensorObj a2 b)⟩))
    nat_right := fun {a b1 b2} v x y => by
      have hs : (Quot.mk (DayRel M F G (M.tensorObj a b1))
          ⟨a, b1, x, G.map v y, M.cat.id (M.tensorObj a b1)⟩ : (dayConv M F G).obj _) =
        (dayConv M F G).map (M.tensorHom (M.cat.id a) v)
          (Quot.mk (DayRel M F G (M.tensorObj a b2))
            ⟨a, b2, x, y, M.cat.id (M.tensorObj a b2)⟩) := by
        have hrel := Quot.sound (DayRel.step_right (M := M) (F := F) (G := G)
          v x y (M.cat.id (M.tensorObj a b1)))
        simpa only [dayConv, M.cat.comp_id, M.cat.id_comp] using hrel
      exact Eq.trans (congrArg (φ.app (M.tensorObj a b1)) hs)
        (φ.nat (M.tensorHom (M.cat.id a) v)
          (Quot.mk (DayRel M F G (M.tensorObj a b2))
            ⟨a, b2, x, y, M.cat.id (M.tensorObj a b2)⟩))
  }
  invFun := fun β => {
    app := fun c =>
      Quot.lift
        (fun g => H.map g.h (β.app g.a g.b g.x g.y))
        (fun _ _ hr => by
          cases hr with
          | step_left u x y h =>
            rw [β.nat_left, ← H.map_comp]
          | step_right v x y h =>
            rw [β.nat_right, ← H.map_comp])
    nat := fun {c1 c2} f s => by
      induction s using Quot.ind with
      | _ g =>
        show H.map (M.cat.comp g.h f) (β.app g.a g.b g.x g.y) =
          H.map f (H.map g.h (β.app g.a g.b g.x g.y))
        exact H.map_comp g.h f (β.app g.a g.b g.x g.y)
  }
  left_inv := fun φ => by
    apply pshHom_ext
    intro c s
    induction s using Quot.ind with
    | _ g =>
      have hnat := φ.nat g.h (Quot.mk (DayRel M F G (M.tensorObj g.a g.b))
        ⟨g.a, g.b, g.x, g.y, M.cat.id (M.tensorObj g.a g.b)⟩)
      have hmap : (dayConv M F G).map g.h
          (Quot.mk (DayRel M F G (M.tensorObj g.a g.b))
            ⟨g.a, g.b, g.x, g.y, M.cat.id (M.tensorObj g.a g.b)⟩) =
          Quot.mk (DayRel M F G c) g := by
        show Quot.mk (DayRel M F G c)
            ⟨g.a, g.b, g.x, g.y, M.cat.comp (M.cat.id (M.tensorObj g.a g.b)) g.h⟩ =
          Quot.mk (DayRel M F G c) g
        rw [M.cat.id_comp]
      exact Eq.trans hnat.symm (congrArg (φ.app c) hmap)
  right_inv := fun β => by
    apply dayBilin_ext
    intro a b x y
    exact H.map_id (M.tensorObj a b) (β.app a b x y)

/-- Left unitor `y(I) ⊛ F ≅ F`. -/
private def dayConvLeftUnitor (M : StrictSymMonCat) (F : Psh M.cat) :
    PshIso (dayConv M (dayUnit M) F) F where
  toHom := {
    app := fun c =>
      Quot.lift
        (fun g =>
          F.map (M.cat.comp (catEqToHom (M.unit_left g.b))
            (M.cat.comp (M.tensorHom g.x (M.cat.id g.b)) g.h)) g.y)
        (fun _ _ hr => by
          cases hr with
          | @step_left _ _ b u x y h =>
            dsimp only [dayUnit, yonedaObj]
            rw [tensorHom_comp_left_id M x u, ← M.cat.comp_assoc]
          | @step_right a b1 b2 v x y h =>
            dsimp only
            rw [← F.map_comp]
            congr 1
            let x' : M.cat.Hom a M.unit := x
            change M.cat.comp v (M.cat.comp (catEqToHom (M.unit_left b1))
                (M.cat.comp (M.tensorHom x' (M.cat.id b1)) h)) =
              M.cat.comp (catEqToHom (M.unit_left b2))
                (M.cat.comp (M.tensorHom x' (M.cat.id b2))
                  (M.cat.comp (M.tensorHom (M.cat.id a) v) h))
            rw [M.cat.comp_assoc, ← tensorHom_unit_left_eq M v, ← M.cat.comp_assoc]
            congr 1
            rw [M.cat.comp_assoc, M.cat.comp_assoc, tensorHom_interchange M x' v])
    nat := fun {c1 c2} f s => by
      induction s using Quot.ind with
      | _ g =>
        show F.map (M.cat.comp (catEqToHom (M.unit_left g.b))
            (M.cat.comp (M.tensorHom g.x (M.cat.id g.b)) (M.cat.comp g.h f))) g.y =
          F.map f (F.map (M.cat.comp (catEqToHom (M.unit_left g.b))
            (M.cat.comp (M.tensorHom g.x (M.cat.id g.b)) g.h)) g.y)
        rw [← F.map_comp, ← M.cat.comp_assoc, ← M.cat.comp_assoc]
  }
  invHom := {
    app := fun c s =>
      Quot.mk (DayRel M (dayUnit M) F c)
        ⟨M.unit, c, M.cat.id M.unit, s, catEqToHom (M.unit_left c).symm⟩
    nat := fun {c1 c2} f s => by
      have hrel := Quot.sound (DayRel.step_right (M := M) (F := dayUnit M) (G := F)
        f (M.cat.id M.unit) s (catEqToHom (M.unit_left c1).symm))
      rw [tensorHom_unit_left_symm_eq M f] at hrel
      exact hrel
  }
  left_inv := by
    apply pshHom_ext
    intro c s
    induction s using Quot.ind with
    | _ g =>
      dsimp only [PshHom.comp, PshHom.id]
      let k := M.cat.comp (catEqToHom (M.unit_left g.b))
        (M.cat.comp (M.tensorHom g.x (M.cat.id g.b)) g.h)
      have h1 : Quot.mk (DayRel M (dayUnit M) F c)
          ⟨M.unit, c, M.cat.id M.unit, F.map k g.y, catEqToHom (M.unit_left c).symm⟩ =
        Quot.mk (DayRel M (dayUnit M) F c)
          ⟨M.unit, g.b, M.cat.id M.unit, g.y,
            M.cat.comp (M.tensorHom (M.cat.id M.unit) k) (catEqToHom (M.unit_left c).symm)⟩ :=
        Quot.sound (DayRel.step_right (M := M) (F := dayUnit M) (G := F)
          k (M.cat.id M.unit) g.y (catEqToHom (M.unit_left c).symm))
      rw [tensorHom_unit_left_symm_eq M k] at h1
      have hk : M.cat.comp (catEqToHom (M.unit_left g.b).symm) k =
          M.cat.comp (M.tensorHom g.x (M.cat.id g.b)) g.h := by
        dsimp only [k]
        rw [M.cat.comp_assoc, catEqToHom_symm_comp, M.cat.id_comp]
      rw [hk] at h1
      have h2 := Quot.sound (DayRel.step_left (M := M) (F := dayUnit M) (G := F)
        g.x (M.cat.id M.unit) g.y g.h)
      have hgx : (dayUnit M).map g.x (M.cat.id M.unit) = g.x := M.cat.id_comp g.x
      rw [hgx] at h2
      exact h1.trans h2.symm
  right_inv := by
    apply pshHom_ext
    intro c s
    dsimp only [PshHom.comp, PshHom.id]
    rw [M.tensor_id, M.cat.id_comp, catEqToHom_comp_symm, F.map_id]

/-- Right unitor `F ⊛ y(I) ≅ F`. -/
private def dayConvRightUnitor (M : StrictSymMonCat) (F : Psh M.cat) :
    PshIso (dayConv M F (dayUnit M)) F where
  toHom := {
    app := fun c =>
      Quot.lift
        (fun g =>
          F.map (M.cat.comp (catEqToHom (M.unit_right g.a))
            (M.cat.comp (M.tensorHom (M.cat.id g.a) g.y) g.h)) g.x)
        (fun _ _ hr => by
          cases hr with
          | @step_left a1 a2 b u x y h =>
            dsimp only
            rw [← F.map_comp]
            congr 1
            let y' : M.cat.Hom b M.unit := y
            change M.cat.comp u (M.cat.comp (catEqToHom (M.unit_right a1))
                (M.cat.comp (M.tensorHom (M.cat.id a1) y') h)) =
              M.cat.comp (catEqToHom (M.unit_right a2))
                (M.cat.comp (M.tensorHom (M.cat.id a2) y')
                  (M.cat.comp (M.tensorHom u (M.cat.id b)) h))
            rw [M.cat.comp_assoc, ← tensorHom_unit_right_eq M u, ← M.cat.comp_assoc]
            congr 1
            rw [M.cat.comp_assoc, M.cat.comp_assoc, ← tensorHom_interchange M u y']
          | @step_right a _ _ v x y h =>
            dsimp only [dayUnit, yonedaObj]
            rw [tensorHom_comp_right_id M y v, ← M.cat.comp_assoc])
    nat := fun {c1 c2} f s => by
      induction s using Quot.ind with
      | _ g =>
        show F.map (M.cat.comp (catEqToHom (M.unit_right g.a))
            (M.cat.comp (M.tensorHom (M.cat.id g.a) g.y) (M.cat.comp g.h f))) g.x =
          F.map f (F.map (M.cat.comp (catEqToHom (M.unit_right g.a))
            (M.cat.comp (M.tensorHom (M.cat.id g.a) g.y) g.h)) g.x)
        rw [← F.map_comp, ← M.cat.comp_assoc, ← M.cat.comp_assoc]
  }
  invHom := {
    app := fun c s =>
      Quot.mk (DayRel M F (dayUnit M) c)
        ⟨c, M.unit, s, M.cat.id M.unit, catEqToHom (M.unit_right c).symm⟩
    nat := fun {c1 c2} f s => by
      have hrel := Quot.sound (DayRel.step_left (M := M) (F := F) (G := dayUnit M)
        f s (M.cat.id M.unit) (catEqToHom (M.unit_right c1).symm))
      rw [tensorHom_unit_right_symm_eq M f] at hrel
      exact hrel
  }
  left_inv := by
    apply pshHom_ext
    intro c s
    induction s using Quot.ind with
    | _ g =>
      dsimp only [PshHom.comp, PshHom.id]
      let k := M.cat.comp (catEqToHom (M.unit_right g.a))
        (M.cat.comp (M.tensorHom (M.cat.id g.a) g.y) g.h)
      have h1 : Quot.mk (DayRel M F (dayUnit M) c)
          ⟨c, M.unit, F.map k g.x, M.cat.id M.unit, catEqToHom (M.unit_right c).symm⟩ =
        Quot.mk (DayRel M F (dayUnit M) c)
          ⟨g.a, M.unit, g.x, M.cat.id M.unit,
            M.cat.comp (M.tensorHom k (M.cat.id M.unit)) (catEqToHom (M.unit_right c).symm)⟩ :=
        Quot.sound (DayRel.step_left (M := M) (F := F) (G := dayUnit M)
          k g.x (M.cat.id M.unit) (catEqToHom (M.unit_right c).symm))
      rw [tensorHom_unit_right_symm_eq M k] at h1
      have hk : M.cat.comp (catEqToHom (M.unit_right g.a).symm) k =
          M.cat.comp (M.tensorHom (M.cat.id g.a) g.y) g.h := by
        dsimp only [k]
        rw [M.cat.comp_assoc, catEqToHom_symm_comp, M.cat.id_comp]
      rw [hk] at h1
      have h2 := Quot.sound (DayRel.step_right (M := M) (F := F) (G := dayUnit M)
        g.y g.x (M.cat.id M.unit) g.h)
      have hgy : (dayUnit M).map g.y (M.cat.id M.unit) = g.y := M.cat.id_comp g.y
      rw [hgy] at h2
      exact h1.trans h2.symm
  right_inv := by
    apply pshHom_ext
    intro c s
    dsimp only [PshHom.comp, PshHom.id]
    rw [M.tensor_id, M.cat.id_comp, catEqToHom_comp_symm, F.map_id]

/-- Symmetry morphism `F ⊛ G → G ⊛ F`. -/
private def dayConvSymHom (M : StrictSymMonCat) (F G : Psh M.cat) :
    PshHom (dayConv M F G) (dayConv M G F) where
  app := fun c =>
    Quot.lift
      (fun g => Quot.mk (DayRel M G F c) ⟨g.b, g.a, g.y, g.x, M.cat.comp (M.swap g.a g.b) g.h⟩)
      (fun _ _ hr => by
        cases hr with
        | step_left u x y h =>
          dsimp only
          rw [M.cat.comp_assoc, M.swap_nat, ← M.cat.comp_assoc]
          exact Quot.sound (DayRel.step_right u y x (M.cat.comp (M.swap _ _) h))
        | step_right v x y h =>
          dsimp only
          rw [M.cat.comp_assoc, M.swap_nat, ← M.cat.comp_assoc]
          exact Quot.sound (DayRel.step_left v y x (M.cat.comp (M.swap _ _) h)))
  nat := fun {c1 c2} f s => by
    induction s using Quot.ind with
    | _ g =>
      show Quot.mk (DayRel M G F c1)
          ⟨g.b, g.a, g.y, g.x, M.cat.comp (M.swap g.a g.b) (M.cat.comp g.h f)⟩ =
        Quot.mk (DayRel M G F c1)
          ⟨g.b, g.a, g.y, g.x, M.cat.comp (M.cat.comp (M.swap g.a g.b) g.h) f⟩
      rw [M.cat.comp_assoc]

/-- Symmetry isomorphism `F ⊛ G ≅ G ⊛ F`. -/
private def dayConvSym (M : StrictSymMonCat) (F G : Psh M.cat) :
    PshIso (dayConv M F G) (dayConv M G F) where
  toHom := dayConvSymHom M F G
  invHom := dayConvSymHom M G F
  left_inv := by
    apply pshHom_ext
    intro c s
    induction s using Quot.ind with
    | _ g =>
      show Quot.mk (DayRel M F G c)
          ⟨g.a, g.b, g.x, g.y, M.cat.comp (M.swap g.b g.a) (M.cat.comp (M.swap g.a g.b) g.h)⟩ =
        Quot.mk (DayRel M F G c) g
      rw [M.cat.comp_assoc, M.swap_inv, M.cat.id_comp]
  right_inv := by
    apply pshHom_ext
    intro c s
    induction s using Quot.ind with
    | _ g =>
      show Quot.mk (DayRel M G F c)
          ⟨g.a, g.b, g.x, g.y, M.cat.comp (M.swap g.b g.a) (M.cat.comp (M.swap g.a g.b) g.h)⟩ =
        Quot.mk (DayRel M G F c) g
      rw [M.cat.comp_assoc, M.swap_inv, M.cat.id_comp]

/-- Helper for the forward associator `(F ⊛ G) ⊛ H → F ⊛ (G ⊛ H)`. -/
private def dayConvAssocToAux (M : StrictSymMonCat) (F G H : Psh M.cat)
    {c d b : M.cat.Obj} (y : H.obj b) (h : M.cat.Hom c (M.tensorObj d b)) :
    (dayConv M F G).obj d → (dayConv M F (dayConv M G H)).obj c :=
  Quot.lift
    (fun g1 =>
      Quot.mk (DayRel M F (dayConv M G H) c)
        ⟨g1.a, M.tensorObj g1.b b, g1.x,
          Quot.mk (DayRel M G H (M.tensorObj g1.b b))
            ⟨g1.b, b, g1.y, y, M.cat.id (M.tensorObj g1.b b)⟩,
          M.cat.comp (catEqToHom (M.tensor_assoc g1.a g1.b b))
            (M.cat.comp (M.tensorHom g1.h (M.cat.id b)) h)⟩)
    (fun _ _ hr => by
      cases hr with
      | step_left u x1 y1 h1 =>
        dsimp only
        have hstep := Quot.sound (DayRel.step_left (M := M) (F := F) (G := dayConv M G H)
          u x1
          (Quot.mk (DayRel M G H (M.tensorObj _ b))
            ⟨_, b, y1, y, M.cat.id (M.tensorObj _ b)⟩)
          (M.cat.comp (catEqToHom (M.tensor_assoc _ _ b))
            (M.cat.comp (M.tensorHom h1 (M.cat.id b)) h)))
        rw [hstep]
        congr 1
        congr 1
        rw [M.cat.comp_assoc, ← M.tensor_id, ← tensorHom_assoc_eq M u (M.cat.id _) (M.cat.id b)]
        rw [← M.cat.comp_assoc]
        congr 1
        rw [M.cat.comp_assoc, ← M.tensor_comp, M.cat.id_comp]
      | step_right v x1 y1 h1 =>
        dsimp only
        have hinner : Quot.mk (DayRel M G H (M.tensorObj _ b))
            ⟨_, b, G.map v y1, y, M.cat.id (M.tensorObj _ b)⟩ =
          (dayConv M G H).map (M.tensorHom v (M.cat.id b))
            (Quot.mk (DayRel M G H (M.tensorObj _ b))
              ⟨_, b, y1, y, M.cat.id (M.tensorObj _ b)⟩) := by
          have hr1 := Quot.sound (DayRel.step_left (M := M) (F := G) (G := H)
            v y1 y (M.cat.id (M.tensorObj _ b)))
          simpa only [dayConv, M.cat.comp_id, M.cat.id_comp] using hr1
        rw [hinner]
        have hstep := Quot.sound (DayRel.step_right (M := M) (F := F) (G := dayConv M G H)
          (M.tensorHom v (M.cat.id b)) x1
          (Quot.mk (DayRel M G H (M.tensorObj _ b))
            ⟨_, b, y1, y, M.cat.id (M.tensorObj _ b)⟩)
          (M.cat.comp (catEqToHom (M.tensor_assoc _ _ b))
            (M.cat.comp (M.tensorHom h1 (M.cat.id b)) h)))
        rw [hstep]
        congr 1
        congr 1
        rw [M.cat.comp_assoc, ← tensorHom_assoc_eq M (M.cat.id _) v (M.cat.id b)]
        rw [← M.cat.comp_assoc]
        congr 1
        rw [M.cat.comp_assoc, ← M.tensor_comp, M.cat.id_comp])

/-- Helper for the backward associator `F ⊛ (G ⊛ H) → (F ⊛ G) ⊛ H`. -/
private def dayConvAssocInvAux (M : StrictSymMonCat) (F G H : Psh M.cat)
    {c a d : M.cat.Obj} (x : F.obj a) (h : M.cat.Hom c (M.tensorObj a d)) :
    (dayConv M G H).obj d → (dayConv M (dayConv M F G) H).obj c :=
  Quot.lift
    (fun g2 =>
      Quot.mk (DayRel M (dayConv M F G) H c)
        ⟨M.tensorObj a g2.a, g2.b,
          Quot.mk (DayRel M F G (M.tensorObj a g2.a))
            ⟨a, g2.a, x, g2.x, M.cat.id (M.tensorObj a g2.a)⟩,
          g2.y,
          M.cat.comp (catEqToHom (M.tensor_assoc a g2.a g2.b).symm)
            (M.cat.comp (M.tensorHom (M.cat.id a) g2.h) h)⟩)
    (fun _ _ hr => by
      cases hr with
      | step_left u x2 y2 h2 =>
        dsimp only
        have hinner : Quot.mk (DayRel M F G (M.tensorObj a _))
            ⟨a, _, x, G.map u x2, M.cat.id (M.tensorObj a _)⟩ =
          (dayConv M F G).map (M.tensorHom (M.cat.id a) u)
            (Quot.mk (DayRel M F G (M.tensorObj a _))
              ⟨a, _, x, x2, M.cat.id (M.tensorObj a _)⟩) := by
          have hr1 := Quot.sound (DayRel.step_right (M := M) (F := F) (G := G)
            u x x2 (M.cat.id (M.tensorObj a _)))
          simpa only [dayConv, M.cat.comp_id, M.cat.id_comp] using hr1
        rw [hinner]
        have hstep := Quot.sound (DayRel.step_left (M := M) (F := dayConv M F G) (G := H)
          (M.tensorHom (M.cat.id a) u)
          (Quot.mk (DayRel M F G (M.tensorObj a _))
            ⟨a, _, x, x2, M.cat.id (M.tensorObj a _)⟩)
          y2
          (M.cat.comp (catEqToHom (M.tensor_assoc a _ _).symm)
            (M.cat.comp (M.tensorHom (M.cat.id a) h2) h)))
        rw [hstep]
        congr 1
        congr 1
        rw [M.cat.comp_assoc, tensorHom_assoc_symm_eq M (M.cat.id a) u (M.cat.id _)]
        rw [← M.cat.comp_assoc]
        congr 1
        rw [M.cat.comp_assoc, ← M.tensor_comp, M.cat.id_comp]
      | step_right v x2 y2 h2 =>
        dsimp only
        have hstep := Quot.sound (DayRel.step_right (M := M) (F := dayConv M F G) (G := H)
          v
          (Quot.mk (DayRel M F G (M.tensorObj a _))
            ⟨a, _, x, x2, M.cat.id (M.tensorObj a _)⟩)
          y2
          (M.cat.comp (catEqToHom (M.tensor_assoc a _ _).symm)
            (M.cat.comp (M.tensorHom (M.cat.id a) h2) h)))
        rw [hstep]
        congr 1
        congr 1
        rw [M.cat.comp_assoc, ← M.tensor_id, tensorHom_assoc_symm_eq M (M.cat.id a) (M.cat.id _) v]
        rw [← M.cat.comp_assoc]
        congr 1
        rw [M.cat.comp_assoc, ← M.tensor_comp, M.cat.id_comp])

/-- Associator `(F ⊛ G) ⊛ H ≅ F ⊛ (G ⊛ H)`. -/
private def dayConvAssoc (M : StrictSymMonCat) (F G H : Psh M.cat) :
    PshIso (dayConv M (dayConv M F G) H) (dayConv M F (dayConv M G H)) where
  toHom := {
    app := fun c =>
      Quot.lift
        (fun g => dayConvAssocToAux M F G H g.y g.h g.x)
        (fun _ _ hr => by
          cases hr with
          | @step_left _ _ b u x y h =>
            dsimp only
            induction x using Quot.ind with
            | _ g1 =>
              show Quot.mk (DayRel M F (dayConv M G H) c)
                  ⟨g1.a, M.tensorObj g1.b b, g1.x,
                    Quot.mk (DayRel M G H (M.tensorObj g1.b b))
                      ⟨g1.b, b, g1.y, y, M.cat.id (M.tensorObj g1.b b)⟩,
                    M.cat.comp (catEqToHom (M.tensor_assoc g1.a g1.b b))
                      (M.cat.comp (M.tensorHom (M.cat.comp g1.h u) (M.cat.id b)) h)⟩ =
                Quot.mk (DayRel M F (dayConv M G H) c)
                  ⟨g1.a, M.tensorObj g1.b b, g1.x,
                    Quot.mk (DayRel M G H (M.tensorObj g1.b b))
                      ⟨g1.b, b, g1.y, y, M.cat.id (M.tensorObj g1.b b)⟩,
                    M.cat.comp (catEqToHom (M.tensor_assoc g1.a g1.b b))
                      (M.cat.comp (M.tensorHom g1.h (M.cat.id b))
                        (M.cat.comp (M.tensorHom u (M.cat.id b)) h))⟩
              rw [tensorHom_comp_left_id M g1.h u, ← M.cat.comp_assoc]
          | step_right v x y h =>
            dsimp only
            induction x using Quot.ind with
            | _ g1 =>
              show Quot.mk (DayRel M F (dayConv M G H) c)
                  ⟨g1.a, M.tensorObj g1.b _, g1.x,
                    Quot.mk (DayRel M G H (M.tensorObj g1.b _))
                      ⟨g1.b, _, g1.y, H.map v y, M.cat.id (M.tensorObj g1.b _)⟩,
                    M.cat.comp (catEqToHom (M.tensor_assoc g1.a g1.b _))
                      (M.cat.comp (M.tensorHom g1.h (M.cat.id _)) h)⟩ =
                Quot.mk (DayRel M F (dayConv M G H) c)
                  ⟨g1.a, M.tensorObj g1.b _, g1.x,
                    Quot.mk (DayRel M G H (M.tensorObj g1.b _))
                      ⟨g1.b, _, g1.y, y, M.cat.id (M.tensorObj g1.b _)⟩,
                    M.cat.comp (catEqToHom (M.tensor_assoc g1.a g1.b _))
                      (M.cat.comp (M.tensorHom g1.h (M.cat.id _))
                        (M.cat.comp (M.tensorHom (M.cat.id _) v) h))⟩
              have hinner : Quot.mk (DayRel M G H (M.tensorObj g1.b _))
                  ⟨g1.b, _, g1.y, H.map v y, M.cat.id (M.tensorObj g1.b _)⟩ =
                (dayConv M G H).map (M.tensorHom (M.cat.id g1.b) v)
                  (Quot.mk (DayRel M G H (M.tensorObj g1.b _))
                    ⟨g1.b, _, g1.y, y, M.cat.id (M.tensorObj g1.b _)⟩) := by
                have hr1 := Quot.sound (DayRel.step_right (M := M) (F := G) (G := H)
                  v g1.y y (M.cat.id (M.tensorObj g1.b _)))
                simpa only [dayConv, M.cat.comp_id, M.cat.id_comp] using hr1
              rw [hinner]
              have hstep := Quot.sound (DayRel.step_right (M := M) (F := F) (G := dayConv M G H)
                (M.tensorHom (M.cat.id g1.b) v) g1.x
                (Quot.mk (DayRel M G H (M.tensorObj g1.b _))
                  ⟨g1.b, _, g1.y, y, M.cat.id (M.tensorObj g1.b _)⟩)
                (M.cat.comp (catEqToHom (M.tensor_assoc g1.a g1.b _))
                  (M.cat.comp (M.tensorHom g1.h (M.cat.id _)) h)))
              rw [hstep]
              congr 1
              congr 1
              rw [M.cat.comp_assoc, ← tensorHom_assoc_eq M (M.cat.id g1.a) (M.cat.id g1.b) v]
              rw [M.tensor_id, ← M.cat.comp_assoc]
              congr 1
              rw [M.cat.comp_assoc, M.cat.comp_assoc, tensorHom_interchange M g1.h v])
    nat := fun {c1 c2} f s => by
      induction s using Quot.ind with
      | _ g =>
        cases g with
        | mk d b x y h =>
          dsimp only [dayConv]
          induction x using Quot.ind with
          | _ g1 =>
            dsimp only [dayConvAssocToAux]
            congr 1
            congr 1
            simp only [M.cat.comp_assoc]
  }
  invHom := {
    app := fun c =>
      Quot.lift
        (fun g => dayConvAssocInvAux M F G H g.x g.h g.y)
        (fun _ _ hr => by
          cases hr with
          | step_left u x y h =>
            dsimp only
            induction y using Quot.ind with
            | _ g2 =>
              show Quot.mk (DayRel M (dayConv M F G) H c)
                  ⟨M.tensorObj _ g2.a, g2.b,
                    Quot.mk (DayRel M F G (M.tensorObj _ g2.a))
                      ⟨_, g2.a, F.map u x, g2.x, M.cat.id (M.tensorObj _ g2.a)⟩,
                    g2.y,
                    M.cat.comp (catEqToHom (M.tensor_assoc _ g2.a g2.b).symm)
                      (M.cat.comp (M.tensorHom (M.cat.id _) g2.h) h)⟩ =
                Quot.mk (DayRel M (dayConv M F G) H c)
                  ⟨M.tensorObj _ g2.a, g2.b,
                    Quot.mk (DayRel M F G (M.tensorObj _ g2.a))
                      ⟨_, g2.a, x, g2.x, M.cat.id (M.tensorObj _ g2.a)⟩,
                    g2.y,
                    M.cat.comp (catEqToHom (M.tensor_assoc _ g2.a g2.b).symm)
                      (M.cat.comp (M.tensorHom (M.cat.id _) g2.h)
                        (M.cat.comp (M.tensorHom u (M.cat.id _)) h))⟩
              have hinner : Quot.mk (DayRel M F G (M.tensorObj _ g2.a))
                  ⟨_, g2.a, F.map u x, g2.x, M.cat.id (M.tensorObj _ g2.a)⟩ =
                (dayConv M F G).map (M.tensorHom u (M.cat.id g2.a))
                  (Quot.mk (DayRel M F G (M.tensorObj _ g2.a))
                    ⟨_, g2.a, x, g2.x, M.cat.id (M.tensorObj _ g2.a)⟩) := by
                have hr1 := Quot.sound (DayRel.step_left (M := M) (F := F) (G := G)
                  u x g2.x (M.cat.id (M.tensorObj _ g2.a)))
                simpa only [dayConv, M.cat.comp_id, M.cat.id_comp] using hr1
              rw [hinner]
              have hstep := Quot.sound (DayRel.step_left (M := M) (F := dayConv M F G) (G := H)
                (M.tensorHom u (M.cat.id g2.a))
                (Quot.mk (DayRel M F G (M.tensorObj _ g2.a))
                  ⟨_, g2.a, x, g2.x, M.cat.id (M.tensorObj _ g2.a)⟩)
                g2.y
                (M.cat.comp (catEqToHom (M.tensor_assoc _ g2.a g2.b).symm)
                  (M.cat.comp (M.tensorHom (M.cat.id _) g2.h) h)))
              rw [hstep]
              congr 1
              congr 1
              rw [M.cat.comp_assoc, tensorHom_assoc_symm_eq M u (M.cat.id g2.a) (M.cat.id g2.b)]
              rw [M.tensor_id, ← M.cat.comp_assoc]
              congr 1
              rw [M.cat.comp_assoc, M.cat.comp_assoc, ← tensorHom_interchange M u g2.h]
          | @step_right a _ _ v x y h =>
            dsimp only
            induction y using Quot.ind with
            | _ g2 =>
              show Quot.mk (DayRel M (dayConv M F G) H c)
                  ⟨M.tensorObj a g2.a, g2.b,
                    Quot.mk (DayRel M F G (M.tensorObj a g2.a))
                      ⟨a, g2.a, x, g2.x, M.cat.id (M.tensorObj a g2.a)⟩,
                    g2.y,
                    M.cat.comp (catEqToHom (M.tensor_assoc a g2.a g2.b).symm)
                      (M.cat.comp (M.tensorHom (M.cat.id a) (M.cat.comp g2.h v)) h)⟩ =
                Quot.mk (DayRel M (dayConv M F G) H c)
                  ⟨M.tensorObj a g2.a, g2.b,
                    Quot.mk (DayRel M F G (M.tensorObj a g2.a))
                      ⟨a, g2.a, x, g2.x, M.cat.id (M.tensorObj a g2.a)⟩,
                    g2.y,
                    M.cat.comp (catEqToHom (M.tensor_assoc a g2.a g2.b).symm)
                      (M.cat.comp (M.tensorHom (M.cat.id a) g2.h)
                        (M.cat.comp (M.tensorHom (M.cat.id a) v) h))⟩
              rw [tensorHom_comp_right_id M g2.h v, ← M.cat.comp_assoc])
    nat := fun {c1 c2} f s => by
      induction s using Quot.ind with
      | _ g =>
        cases g with
        | mk a d x y h =>
          dsimp only [dayConv]
          induction y using Quot.ind with
          | _ g2 =>
            dsimp only [dayConvAssocInvAux]
            congr 1
            congr 1
            simp only [M.cat.comp_assoc]
  }
  left_inv := by
    apply pshHom_ext
    intro c s
    induction s using Quot.ind with
    | _ g =>
      cases g with
      | mk d b x y h =>
        dsimp only [PshHom.comp, PshHom.id]
        induction x using Quot.ind with
        | _ g1 =>
          dsimp only [dayConvAssocToAux, dayConvAssocInvAux]
          rw [M.tensor_id, M.cat.id_comp, M.cat.comp_assoc, catEqToHom_symm_comp, M.cat.id_comp]
          have hrel := Quot.sound (DayRel.step_left (M := M) (F := dayConv M F G) (G := H)
            g1.h
            (Quot.mk (DayRel M F G (M.tensorObj g1.a g1.b))
              ⟨g1.a, g1.b, g1.x, g1.y, M.cat.id (M.tensorObj g1.a g1.b)⟩)
            y h)
          have hmap : (dayConv M F G).map g1.h
              (Quot.mk (DayRel M F G (M.tensorObj g1.a g1.b))
                ⟨g1.a, g1.b, g1.x, g1.y, M.cat.id (M.tensorObj g1.a g1.b)⟩) =
              Quot.mk (DayRel M F G d) g1 := by
            show Quot.mk (DayRel M F G d)
                ⟨g1.a, g1.b, g1.x, g1.y, M.cat.comp (M.cat.id (M.tensorObj g1.a g1.b)) g1.h⟩ =
              Quot.mk (DayRel M F G d) g1
            rw [M.cat.id_comp]
          rw [hmap] at hrel
          exact hrel.symm
  right_inv := by
    apply pshHom_ext
    intro c s
    induction s using Quot.ind with
    | _ g =>
      cases g with
      | mk a d x y h =>
        dsimp only [PshHom.comp, PshHom.id]
        induction y using Quot.ind with
        | _ g2 =>
          dsimp only [dayConvAssocToAux, dayConvAssocInvAux]
          rw [M.tensor_id, M.cat.id_comp, M.cat.comp_assoc, catEqToHom_comp_symm, M.cat.id_comp]
          have hrel := Quot.sound (DayRel.step_right (M := M) (F := F) (G := dayConv M G H)
            g2.h x
            (Quot.mk (DayRel M G H (M.tensorObj g2.a g2.b))
              ⟨g2.a, g2.b, g2.x, g2.y, M.cat.id (M.tensorObj g2.a g2.b)⟩)
            h)
          have hmap : (dayConv M G H).map g2.h
              (Quot.mk (DayRel M G H (M.tensorObj g2.a g2.b))
                ⟨g2.a, g2.b, g2.x, g2.y, M.cat.id (M.tensorObj g2.a g2.b)⟩) =
              Quot.mk (DayRel M G H d) g2 := by
            show Quot.mk (DayRel M G H d)
                ⟨g2.a, g2.b, g2.x, g2.y, M.cat.comp (M.cat.id (M.tensorObj g2.a g2.b)) g2.h⟩ =
              Quot.mk (DayRel M G H d) g2
            rw [M.cat.id_comp]
          rw [hmap] at hrel
          exact hrel.symm

/-! ## Section 4: Part 3 — Strong Symmetric Monoidal Yoneda Embedding -/

private def dayConvYonedaIso (M : StrictSymMonCat) (a b : M.cat.Obj) :
    PshIso (dayConv M (yonedaObj M.cat a) (yonedaObj M.cat b))
      (yonedaObj M.cat (M.tensorObj a b)) where
  toHom := {
    app := fun _ =>
      Quot.lift
        (fun g => M.cat.comp (M.tensorHom g.x g.y) g.h)
        (fun _ _ hr => by
          cases hr with
          | @step_left a1 a2 b' u x y h =>
            let x' : M.cat.Hom a2 a := x
            let y' : M.cat.Hom b' b := y
            change M.cat.comp (M.tensorHom (M.cat.comp x' u) y') h =
              M.cat.comp (M.tensorHom x' y') (M.cat.comp (M.tensorHom u (M.cat.id b')) h)
            have h1 : M.tensorHom (M.cat.comp x' u) y' =
                M.cat.comp (M.tensorHom x' y') (M.tensorHom u (M.cat.id b')) := by
              rw [← M.tensor_comp, M.cat.comp_id]
            rw [h1, ← M.cat.comp_assoc]
          | @step_right a' b1 b2 v x y h =>
            let x' : M.cat.Hom a' a := x
            let y' : M.cat.Hom b2 b := y
            change M.cat.comp (M.tensorHom x' (M.cat.comp y' v)) h =
              M.cat.comp (M.tensorHom x' y') (M.cat.comp (M.tensorHom (M.cat.id a') v) h)
            have h1 : M.tensorHom x' (M.cat.comp y' v) =
                M.cat.comp (M.tensorHom x' y') (M.tensorHom (M.cat.id a') v) := by
              rw [← M.tensor_comp, M.cat.comp_id]
            rw [h1, ← M.cat.comp_assoc])
    nat := fun {c1 c2} f s => by
      induction s using Quot.ind with
      | _ g =>
        show M.cat.comp (M.tensorHom g.x g.y) (M.cat.comp g.h f) =
          M.cat.comp (M.cat.comp (M.tensorHom g.x g.y) g.h) f
        exact M.cat.comp_assoc (M.tensorHom g.x g.y) g.h f
  }
  invHom := {
    app := fun c f =>
      Quot.mk (DayRel M (yonedaObj M.cat a) (yonedaObj M.cat b) c)
        ⟨a, b, M.cat.id a, M.cat.id b, f⟩
    nat := fun _ _ => rfl
  }
  left_inv := by
    apply pshHom_ext
    intro c s
    induction s using Quot.ind with
    | _ g =>
      dsimp only [PshHom.comp, PshHom.id]
      let gx : M.cat.Hom g.a a := g.x
      let gy : M.cat.Hom g.b b := g.y
      have h1 := Quot.sound (DayRel.step_left (M := M)
        (F := yonedaObj M.cat a) (G := yonedaObj M.cat b)
        gx (M.cat.id a) gy g.h)
      have hgx : (yonedaObj M.cat a).map gx (M.cat.id a) = gx := M.cat.id_comp gx
      rw [hgx] at h1
      have h2 := Quot.sound (DayRel.step_right (M := M)
        (F := yonedaObj M.cat a) (G := yonedaObj M.cat b)
        gy (M.cat.id a) (M.cat.id b)
        (M.cat.comp (M.tensorHom gx (M.cat.id g.b)) g.h))
      have hgy : (yonedaObj M.cat b).map gy (M.cat.id b) = gy := M.cat.id_comp gy
      rw [hgy] at h2
      have h12 := h1.trans h2
      have hm : M.cat.comp (M.tensorHom (M.cat.id a) gy)
            (M.cat.comp (M.tensorHom gx (M.cat.id g.b)) g.h) =
          M.cat.comp (M.tensorHom gx gy) g.h := by
        rw [M.cat.comp_assoc, ← M.tensor_comp, M.cat.id_comp, M.cat.comp_id]
      rw [hm] at h12
      exact h12.symm
  right_inv := by
    apply pshHom_ext
    intro c f
    let f' : M.cat.Hom c (M.tensorObj a b) := f
    change M.cat.comp (M.tensorHom (M.cat.id a) (M.cat.id b)) f' = f'
    rw [M.tensor_id, M.cat.id_comp]

private theorem dayConvYonedaIso_sym (M : StrictSymMonCat) (a b : M.cat.Obj) :
    PshHom.comp (dayConvYonedaIso M b a).toHom
        (dayConvSym M (yonedaObj M.cat a) (yonedaObj M.cat b)).toHom =
      PshHom.comp (yonedaHom M.cat (M.swap a b)) (dayConvYonedaIso M a b).toHom := by
  apply pshHom_ext
  intro c s
  induction s using Quot.ind with
  | _ g =>
    let gx : M.cat.Hom g.a a := g.x
    let gy : M.cat.Hom g.b b := g.y
    change M.cat.comp (M.tensorHom gy gx) (M.cat.comp (M.swap g.a g.b) g.h) =
      M.cat.comp (M.swap a b) (M.cat.comp (M.tensorHom gx gy) g.h)
    rw [M.cat.comp_assoc, M.cat.comp_assoc, M.swap_nat gx gy]

/-! ## Section 5: Part 4 — Fibrational / Grothendieck Construction Route -/

private def elFibFiberIso (C : Cat) (F : Psh C) (c : C.Obj) :
    TypeIso (fibOver (elFib F) c) (F.obj c) where
  toFun := fun p => p.2 ▸ p.1.elem
  invFun := fun s => ⟨⟨c, s⟩, rfl⟩
  left_inv := fun ⟨⟨_, _⟩, hb⟩ => by cases hb; rfl
  right_inv := fun _ => rfl

private def elFibMap {C : Cat} {F G : Psh C} (φ : PshHom F G) :
    DiscFibHom (elFib F) (elFib G) where
  onObj := fun x => ⟨x.base, φ.app x.base x.elem⟩
  onHom := fun f => {
    hom := f.hom
    compat := by rw [← φ.nat, f.compat]
  }
  on_id := fun _ => rfl
  on_comp := fun _ _ => rfl
  comm_proj := fun _ => rfl

private theorem elHom_heq {C : Cat} {F : Psh C}
    {x1 x2 y1 y2 : ElObj F} (hx : x1 = x2) (hy : y1 = y2)
    {f1 : ElHom x1 y1} {f2 : ElHom x2 y2} (h : HEq f1.hom f2.hom) :
    HEq f1 f2 := by
  cases hx
  cases hy
  cases f1
  cases f2
  cases h
  rfl

private def elFibIso {C : Cat} {F G : Psh C} (iso : PshIso F G) :
    DiscFibIso (elFib F) (elFib G) where
  toHom := elFibMap iso.toHom
  invHom := elFibMap iso.invHom
  left_inv_obj := fun x => by
    cases x with
    | mk b e =>
      dsimp only [elFibMap]
      congr 1
      have h := congrFun (congrFun (congrArg PshHom.app iso.left_inv) b) e
      exact h
  right_inv_obj := fun y => by
    cases y with
    | mk b e =>
      dsimp only [elFibMap]
      congr 1
      have h := congrFun (congrFun (congrArg PshHom.app iso.right_inv) b) e
      exact h
  left_inv_hom := fun {x y} f => by
    have hx : (elFibMap iso.invHom).onObj ((elFibMap iso.toHom).onObj x) = x := by
      cases x with
      | mk b e =>
        dsimp only [elFibMap]
        congr 1
        exact congrFun (congrFun (congrArg PshHom.app iso.left_inv) b) e
    have hy : (elFibMap iso.invHom).onObj ((elFibMap iso.toHom).onObj y) = y := by
      cases y with
      | mk b e =>
        dsimp only [elFibMap]
        congr 1
        exact congrFun (congrFun (congrArg PshHom.app iso.left_inv) b) e
    exact elHom_heq hx hy HEq.rfl
  right_inv_hom := fun {x y} g => by
    have hx : (elFibMap iso.toHom).onObj ((elFibMap iso.invHom).onObj x) = x := by
      cases x with
      | mk b e =>
        dsimp only [elFibMap]
        congr 1
        exact congrFun (congrFun (congrArg PshHom.app iso.right_inv) b) e
    have hy : (elFibMap iso.toHom).onObj ((elFibMap iso.invHom).onObj y) = y := by
      cases y with
      | mk b e =>
        dsimp only [elFibMap]
        congr 1
        exact congrFun (congrFun (congrArg PshHom.app iso.right_inv) b) e
    exact elHom_heq hx hy HEq.rfl

/-! ## Main Theorem Proof -/

private theorem main_proof :
    (∀ (C : Cat) (a : C.Obj) (F : Psh C),
      Nonempty (TypeIso (PshHom (yonedaObj C a) F) (F.obj a))) ∧
    (∀ (C : Cat) (a b : C.Obj),
      ∃ iso : TypeIso (C.Hom a b) (PshHom (yonedaObj C a) (yonedaObj C b)),
        iso.toFun = yonedaHom C) ∧
    (∀ (M : StrictSymMonCat) (F G H : Psh M.cat),
      Nonempty (TypeIso (PshHom (dayConv M F G) H) (DayBilin M F G H)) ∧
      Nonempty (PshIso (dayConv M (dayUnit M) F) F) ∧
      Nonempty (PshIso (dayConv M F (dayUnit M)) F) ∧
      Nonempty (PshIso (dayConv M (dayConv M F G) H) (dayConv M F (dayConv M G H))) ∧
      Nonempty (PshIso (dayConv M F G) (dayConv M G F))) ∧
    (∀ (M : StrictSymMonCat) (a b : M.cat.Obj),
      ∃ (isoAB : PshIso (dayConv M (yonedaObj M.cat a) (yonedaObj M.cat b))
          (yonedaObj M.cat (M.tensorObj a b)))
        (isoBA : PshIso (dayConv M (yonedaObj M.cat b) (yonedaObj M.cat a))
          (yonedaObj M.cat (M.tensorObj b a)))
        (sym : PshIso (dayConv M (yonedaObj M.cat a) (yonedaObj M.cat b))
          (dayConv M (yonedaObj M.cat b) (yonedaObj M.cat a))),
        PshHom.comp isoBA.toHom sym.toHom =
          PshHom.comp (yonedaHom M.cat (M.swap a b)) isoAB.toHom) ∧
    ((∀ (C : Cat) (F : Psh C) (c : C.Obj), Nonempty (TypeIso (fibOver (elFib F) c) (F.obj c))) ∧
      (∀ (M : StrictSymMonCat) (a b : M.cat.Obj),
        Nonempty (DiscFibIso
          (elFib (dayConv M (yonedaObj M.cat a) (yonedaObj M.cat b)))
          (sliceFib M.cat (M.tensorObj a b))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C a F
    exact ⟨yonedaIso C a F⟩
  · intro C a b
    exact ⟨yonedaFullFaithful C a b, rfl⟩
  · intro M F G H
    exact ⟨⟨dayConvUniv M F G H⟩, ⟨dayConvLeftUnitor M F⟩, ⟨dayConvRightUnitor M F⟩,
      ⟨dayConvAssoc M F G H⟩, ⟨dayConvSym M F G⟩⟩
  · intro M a b
    exact ⟨dayConvYonedaIso M a b, dayConvYonedaIso M b a,
      dayConvSym M (yonedaObj M.cat a) (yonedaObj M.cat b),
      dayConvYonedaIso_sym M a b⟩
  · refine ⟨?_, ?_⟩
    · intro C F c
      exact ⟨elFibFiberIso C F c⟩
    · intro M a b
      exact ⟨elFibIso (dayConvYonedaIso M a b)⟩

end OMA.P_mo_485000

theorem OMA.solution : type_of% @OMA.S_mo_485000.main :=
  OMA.P_mo_485000.main_proof
