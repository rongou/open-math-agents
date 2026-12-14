import OMAStatements.S_mo_374958

namespace OMA.P_mo_374958

open OMA.S_mo_374958

/-! ## Basic Extensionality and Functor/Iso Helpers -/

private theorem pshHom_ext {C : SmallCat} {X Y : Presheaf C} {f g : PshHom X Y}
    (h : ∀ (c : C.Obj) (x : X.obj c), f.app c x = g.app c x) : f = g := by
  cases f; cases g
  congr
  funext c x
  exact h c x

private theorem copshHom_ext {C : SmallCat} {X Y : Copresheaf C} {f g : CopshHom X Y}
    (h : ∀ (c : C.Obj) (x : X.obj c), f.app c x = g.app c x) : f = g := by
  cases f; cases g
  congr
  funext c x
  exact h c x

private theorem isbellHom_ext {C : SmallCat} {A B : IsbellObj C} {f g : IsbellHom A B}
    (hp : f.toPsh = g.toPsh) (hc : f.toCopsh = g.toCopsh) : f = g := by
  cases f; cases g
  cases hp; cases hc
  rfl

private def isoRefl {C : LargeCat} (X : C.Obj) : Iso X X where
  hom := C.id X
  inv := C.id X
  hom_inv := C.id_comp (C.id X)
  inv_hom := C.id_comp (C.id X)

private def isoSymm {C : LargeCat} {X Y : C.Obj} (e : Iso X Y) : Iso Y X where
  hom := e.inv
  inv := e.hom
  hom_inv := e.inv_hom
  inv_hom := e.hom_inv

private def isoTrans {C : LargeCat} {X Y Z : C.Obj} (e1 : Iso X Y) (e2 : Iso Y Z) : Iso X Z where
  hom := C.comp e2.hom e1.hom
  inv := C.comp e1.inv e2.inv
  hom_inv := by
    rw [C.comp_assoc, ← C.comp_assoc e2.inv, e2.hom_inv, C.id_comp, e1.hom_inv]
  inv_hom := by
    rw [C.comp_assoc, ← C.comp_assoc e1.hom, e1.inv_hom, C.id_comp, e2.inv_hom]

private def mapIso {C D : LargeCat} (F : LFunctor C D) {X Y : C.Obj} (e : Iso X Y) :
    Iso (F.obj X) (F.obj Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv := by rw [← F.map_comp, e.hom_inv, F.map_id]
  inv_hom := by rw [← F.map_comp, e.inv_hom, F.map_id]

/-! ## Section 1: Part 1 (Isbell Adjunction and Fully Faithful Embeddings) -/

private def isbellO (C : SmallCat) : LFunctor (PshCat C) (CopshOpCat C) where
  obj X := {
    obj := fun d => PshHom X ((yoneda C).obj d)
    map := fun {d1 d2} g tau => {
      app := fun c x => C.comp g (tau.app c x)
      nat := fun {c1 c2} f x => by
        change C.comp g (tau.app c1 (X.map f x)) = C.comp (C.comp g (tau.app c2 x)) f
        rw [tau.nat f x]
        exact (C.comp_assoc g (tau.app c2 x) f).symm
    }
    map_id := fun d tau => pshHom_ext (fun c x => C.id_comp (tau.app c x))
    map_comp := fun g f tau => pshHom_ext (fun c x => C.comp_assoc g f (tau.app c x))
  }
  map {X1 X2} f := {
    app := fun d tau => {
      app := fun c x => tau.app c (f.app c x)
      nat := fun {c1 c2} u x => by
        rw [f.nat u x]
        exact tau.nat u (f.app c2 x)
    }
    nat := fun {d1 d2} g tau => pshHom_ext (fun _ _ => rfl)
  }
  map_id _ := copshHom_ext (fun _ _ => pshHom_ext (fun _ _ => rfl))
  map_comp _ _ := copshHom_ext (fun _ _ => pshHom_ext (fun _ _ => rfl))

private def isbellSpec (C : SmallCat) : LFunctor (CopshOpCat C) (PshCat C) where
  obj Y := {
    obj := fun c => CopshHom Y ((coyoneda C).obj c)
    map := fun {c1 c2} f sigma => {
      app := fun d y => C.comp (sigma.app d y) f
      nat := fun {d1 d2} g y => by
        change C.comp (sigma.app d2 (Y.map g y)) f = C.comp g (C.comp (sigma.app d1 y) f)
        rw [sigma.nat g y]
        exact C.comp_assoc g (sigma.app d1 y) f
    }
    map_id := fun c sigma => copshHom_ext (fun d y => C.comp_id (sigma.app d y))
    map_comp := fun g f sigma => copshHom_ext (fun d y => (C.comp_assoc (sigma.app d y) g f).symm)
  }
  map {Y1 Y2} g := {
    app := fun c sigma => {
      app := fun d y => sigma.app d (g.app d y)
      nat := fun {d1 d2} u y => by
        rw [g.nat u y]
        exact sigma.nat u (g.app d1 y)
    }
    nat := fun {c1 c2} f sigma => copshHom_ext (fun _ _ => rfl)
  }
  map_id _ := pshHom_ext (fun _ _ => copshHom_ext (fun _ _ => rfl))
  map_comp _ _ := pshHom_ext (fun _ _ => copshHom_ext (fun _ _ => rfl))

private def isbellAdj (C : SmallCat) : Adjunction (isbellO C) (isbellSpec C) where
  homEquiv X Y := {
    toFun := fun h => {
      app := fun c x => {
        app := fun d y => (h.app d y).app c x
        nat := fun {d1 d2} g y => by
          have h1 := congrArg (fun tau : PshHom X ((yoneda C).obj d2) => tau.app c x) (h.nat g y)
          exact h1
      }
      nat := fun {c1 c2} f x => copshHom_ext (fun d y => (h.app d y).nat f x)
    }
    invFun := fun k => {
      app := fun d y => {
        app := fun c x => (k.app c x).app d y
        nat := fun {c1 c2} f x => by
          have h1 := congrArg (fun sigma : CopshHom Y ((coyoneda C).obj c1) => sigma.app d y) (k.nat f x)
          exact h1
      }
      nat := fun {d1 d2} g y => pshHom_ext (fun c x => (k.app c x).nat g y)
    }
    left_inv := fun _ => copshHom_ext (fun _ _ => pshHom_ext (fun _ _ => rfl))
    right_inv := fun _ => pshHom_ext (fun _ _ => copshHom_ext (fun _ _ => rfl))
  }
  naturality_left _ _ := pshHom_ext (fun _ _ => copshHom_ext (fun _ _ => rfl))
  naturality_right _ _ := pshHom_ext (fun _ _ => copshHom_ext (fun _ _ => rfl))

private def envLeftEmbed (C : SmallCat) : LFunctor (PshCat C) (EnvCat C) where
  obj X := {
    psh := X
    copsh := (isbellO C).obj X
    cyl := fun c _ x tau => tau.app c x
    cyl_left := fun f x tau => tau.nat f x
    cyl_right := fun _ _ _ => rfl
  }
  map f := {
    toPsh := f
    toCopsh := (isbellO C).map f
    compat := fun _ _ _ _ => rfl
  }
  map_id _ := isbellHom_ext rfl (copshHom_ext (fun _ _ => pshHom_ext (fun _ _ => rfl)))
  map_comp _ _ := isbellHom_ext rfl (copshHom_ext (fun _ _ => pshHom_ext (fun _ _ => rfl)))

private def envRightEmbed (C : SmallCat) : LFunctor (CopshOpCat C) (EnvCat C) where
  obj Y := {
    psh := (isbellSpec C).obj Y
    copsh := Y
    cyl := fun _ d sigma y => sigma.app d y
    cyl_left := fun _ _ _ => rfl
    cyl_right := fun g sigma y => sigma.nat g y
  }
  map g := {
    toPsh := (isbellSpec C).map g
    toCopsh := g
    compat := fun _ _ _ _ => rfl
  }
  map_id _ := isbellHom_ext (pshHom_ext (fun _ _ => copshHom_ext (fun _ _ => rfl))) rfl
  map_comp _ _ := isbellHom_ext (pshHom_ext (fun _ _ => copshHom_ext (fun _ _ => rfl))) rfl

private def envLeftAdj (C : SmallCat) : Adjunction (envLeftEmbed C) (envForgetPsh C) where
  homEquiv X A := {
    toFun := fun h => h.toPsh
    invFun := fun f => {
      toPsh := f
      toCopsh := {
        app := fun d y => {
          app := fun c x => A.cyl c d (f.app c x) y
          nat := fun {c1 c2} u x => by
            rw [f.nat u x]
            exact A.cyl_left u (f.app c2 x) y
        }
        nat := fun {d1 d2} g y => pshHom_ext (fun c x => A.cyl_right g (f.app c x) y)
      }
      compat := fun _ _ _ _ => rfl
    }
    left_inv := fun h => isbellHom_ext rfl (copshHom_ext (fun d y => pshHom_ext (fun c x => h.compat c d x y)))
    right_inv := fun _ => rfl
  }
  naturality_left _ _ := rfl
  naturality_right _ _ := rfl

private def envRightAdj (C : SmallCat) : Adjunction (envForgetCopsh C) (envRightEmbed C) where
  homEquiv A Y := {
    toFun := fun g => {
      toPsh := {
        app := fun c x => {
          app := fun d y => A.cyl c d x (g.app d y)
          nat := fun {d1 d2} u y => by
            rw [g.nat u y]
            exact A.cyl_right u x (g.app d1 y)
        }
        nat := fun {c1 c2} f x => copshHom_ext (fun d y => A.cyl_left f x (g.app d y))
      }
      toCopsh := g
      compat := fun _ _ _ _ => rfl
    }
    invFun := fun h => h.toCopsh
    left_inv := fun _ => rfl
    right_inv := fun h => isbellHom_ext (pshHom_ext (fun c x => copshHom_ext (fun d y => (h.compat c d x y).symm))) rfl
  }
  naturality_left f h := isbellHom_ext (pshHom_ext (fun c x => copshHom_ext (fun d y => (f.compat c d x (h.app d y)).symm))) rfl
  naturality_right _ _ := isbellHom_ext (pshHom_ext (fun _ _ => copshHom_ext (fun _ _ => rfl))) rfl

private theorem envLeftEmbed_ff (C : SmallCat) : IsFullyFaithfulL (envLeftEmbed C) := by
  intro X Y
  refine ⟨fun h => h.toPsh, fun _ => rfl, fun h => ?_⟩
  refine isbellHom_ext rfl ?_
  apply copshHom_ext; intro d tau
  apply pshHom_ext; intro c x
  exact h.compat c d x tau

private theorem envRightEmbed_ff (C : SmallCat) : IsFullyFaithfulL (envRightEmbed C) := by
  intro X Y
  refine ⟨fun h => h.toCopsh, fun _ => rfl, fun h => ?_⟩
  refine isbellHom_ext ?_ rfl
  apply pshHom_ext; intro c sigma
  apply copshHom_ext; intro d y
  exact (h.compat c d sigma y).symm

private theorem isbellEmbed_ff (C : SmallCat) : IsFullyFaithfulS (isbellEmbed C) := by
  intro X Y
  refine ⟨fun h => h.toPsh.app X (C.id X), fun f => C.comp_id f, fun h => ?_⟩
  apply isbellHom_ext
  · apply pshHom_ext; intro d a
    let a' : C.Hom d X := a
    have h1 : h.toPsh.app d (C.comp (C.id X) a') = C.comp (h.toPsh.app X (C.id X)) a' := h.toPsh.nat a' (C.id X)
    rw [C.id_comp] at h1
    exact h1.symm
  · apply copshHom_ext; intro d b
    let b' : C.Hom Y d := b
    let v : C.Hom X d := h.toCopsh.app d b'
    have h1 : C.comp b' (h.toPsh.app X (C.id X)) = C.comp v (C.id X) := h.compat X d (C.id X) b'
    exact h1.trans (C.comp_id v)

private def envLeftYonedaIso (C : SmallCat) :
    SNatIso (SFunctor.postcomp (envLeftEmbed C) (yoneda C)) (isbellEmbed C) where
  hom c := {
    toPsh := (PshCat C).id ((yoneda C).obj c)
    toCopsh := {
      app := fun d b => (yoneda C).map b
      nat := fun {d1 d2} g b => pshHom_ext (fun _ a => C.comp_assoc g b a)
    }
    compat := fun _ _ _ _ => rfl
  }
  inv c := {
    toPsh := (PshCat C).id ((yoneda C).obj c)
    toCopsh := {
      app := fun _ tau => tau.app c (C.id c)
      nat := fun _ _ => rfl
    }
    compat := fun d1 d2 a tau => by
      let a' : C.Hom d1 c := a
      let tau' : PshHom ((yoneda C).obj c) ((yoneda C).obj d2) := tau
      have h1 : tau'.app d1 (C.comp (C.id c) a') = C.comp (tau'.app c (C.id c)) a' := tau'.nat a' (C.id c)
      rw [C.id_comp] at h1
      exact h1
  }
  hom_inv c := by
    refine isbellHom_ext rfl ?_
    apply copshHom_ext; intro d tau
    apply pshHom_ext; intro e a
    let a' : C.Hom e c := a
    let tau' : PshHom ((yoneda C).obj c) ((yoneda C).obj d) := tau
    have h1 : tau'.app e (C.comp (C.id c) a') = C.comp (tau'.app c (C.id c)) a' := tau'.nat a' (C.id c)
    rw [C.id_comp] at h1
    exact h1.symm
  inv_hom c := by
    refine isbellHom_ext rfl ?_
    apply copshHom_ext; intro d b
    exact C.comp_id b
  naturality {c1 c2} f := by
    refine isbellHom_ext rfl ?_
    apply copshHom_ext; intro d b
    apply pshHom_ext; intro e a
    exact (C.comp_assoc b f a).symm

private def envRightCoyonedaIso (C : SmallCat) :
    SNatIso (SFunctor.postcomp (envRightEmbed C) (coyoneda C)) (isbellEmbed C) where
  hom c := {
    toPsh := {
      app := fun _ sigma => sigma.app c (C.id c)
      nat := fun _ _ => rfl
    }
    toCopsh := (CopshOpCat C).id ((coyoneda C).obj c)
    compat := fun d1 d2 sigma b => by
      let b' : C.Hom c d2 := b
      let sigma' : CopshHom ((coyoneda C).obj c) ((coyoneda C).obj d1) := sigma
      have h1 : sigma'.app d2 (C.comp b' (C.id c)) = C.comp b' (sigma'.app c (C.id c)) := sigma'.nat b' (C.id c)
      rw [C.comp_id] at h1
      exact h1.symm
  }
  inv c := {
    toPsh := {
      app := fun _ a => (coyoneda C).map a
      nat := fun {d1 d2} f a => copshHom_ext (fun _ b => (C.comp_assoc b a f).symm)
    }
    toCopsh := (CopshOpCat C).id ((coyoneda C).obj c)
    compat := fun _ _ _ _ => rfl
  }
  hom_inv c := by
    refine isbellHom_ext ?_ rfl
    apply pshHom_ext; intro d sigma
    apply copshHom_ext; intro e b
    let b' : C.Hom c e := b
    let sigma' : CopshHom ((coyoneda C).obj c) ((coyoneda C).obj d) := sigma
    have h1 : sigma'.app e (C.comp b' (C.id c)) = C.comp b' (sigma'.app c (C.id c)) := sigma'.nat b' (C.id c)
    rw [C.comp_id] at h1
    exact h1.symm
  inv_hom c := by
    refine isbellHom_ext ?_ rfl
    apply pshHom_ext; intro d a
    exact C.id_comp a
  naturality {c1 c2} f := by
    refine isbellHom_ext ?_ rfl
    apply pshHom_ext; intro d sigma
    let sigma' : CopshHom ((coyoneda C).obj c1) ((coyoneda C).obj d) := sigma
    have h1 : sigma'.app c2 (C.comp f (C.id c1)) = C.comp f (sigma'.app c1 (C.id c1)) := sigma'.nat f (C.id c1)
    change sigma'.app c2 (C.comp (C.id c2) f) = C.comp f (sigma'.app c1 (C.id c1))
    rw [C.id_comp]
    rw [C.comp_id] at h1
    exact h1

private theorem part1_proof (C : SmallCat) :
    ∃ (O : LFunctor (PshCat C) (CopshOpCat C))
      (Spec : LFunctor (CopshOpCat C) (PshCat C))
      (L : LFunctor (PshCat C) (EnvCat C))
      (R : LFunctor (CopshOpCat C) (EnvCat C)),
      Nonempty (Adjunction O Spec) ∧
      Nonempty (Adjunction L (envForgetPsh C)) ∧
      Nonempty (Adjunction (envForgetCopsh C) R) ∧
      IsFullyFaithfulL L ∧
      IsFullyFaithfulL R ∧
      IsFullyFaithfulS (isbellEmbed C) ∧
      Nonempty (SNatIso (SFunctor.postcomp L (yoneda C)) (isbellEmbed C)) ∧
      Nonempty (SNatIso (SFunctor.postcomp R (coyoneda C)) (isbellEmbed C)) :=
  ⟨isbellO C, isbellSpec C, envLeftEmbed C, envRightEmbed C,
    ⟨isbellAdj C⟩, ⟨envLeftAdj C⟩, ⟨envRightAdj C⟩,
    envLeftEmbed_ff C, envRightEmbed_ff C, isbellEmbed_ff C,
    ⟨envLeftYonedaIso C⟩, ⟨envRightCoyonedaIso C⟩⟩

/-! ## Section 2: Part 2 (Bicompleteness and Orthogonal Cylinder Factorization System on Env(C)) -/

private inductive CopshColimRel {C J : SmallCat} (D : SFunctor J (EnvCat C)) (d : C.Obj) :
    (Σ j : J.Obj, (D.obj j).copsh.obj d) -> (Σ j : J.Obj, (D.obj j).copsh.obj d) -> Prop where
  | step {j k : J.Obj} (u : J.Hom j k) (y : (D.obj k).copsh.obj d) :
      CopshColimRel D d ⟨j, (D.map u).toCopsh.app d y⟩ ⟨k, y⟩

private def envLimObj {C J : SmallCat} (D : SFunctor J (EnvCat C)) : IsbellObj C where
  psh := {
    obj := fun c => { x : ∀ j : J.Obj, (D.obj j).psh.obj c //
      ∀ {j k : J.Obj} (u : J.Hom j k), (D.map u).toPsh.app c (x j) = x k }
    map := fun {c1 c2} f x =>
      ⟨fun j => (D.obj j).psh.map f (x.1 j), fun {j k} u => by
        dsimp only; rw [(D.map u).toPsh.nat f (x.1 j), x.2 u]⟩
    map_id := fun c x => Subtype.ext (funext (fun j => (D.obj j).psh.map_id c (x.1 j)))
    map_comp := fun g f x => Subtype.ext (funext (fun j => (D.obj j).psh.map_comp g f (x.1 j)))
  }
  copsh := {
    obj := fun d => Quot (CopshColimRel D d)
    map := fun {d1 d2} g =>
      Quot.lift (fun p => Quot.mk (CopshColimRel D d2) ⟨p.1, (D.obj p.1).copsh.map g p.2⟩) (by
        intro p1 p2 hr
        cases hr with
        | step u y =>
          dsimp only
          rw [← (D.map u).toCopsh.nat g y]
          exact Quot.sound (CopshColimRel.step u ((D.obj _).copsh.map g y)))
    map_id := fun d q => by
      induction q using Quot.ind with
      | _ p =>
        exact congrArg (Quot.mk (CopshColimRel D d)) (Sigma.ext rfl (heq_of_eq ((D.obj p.1).copsh.map_id d p.2)))
    map_comp := fun g f q => by
      induction q using Quot.ind with
      | _ p =>
        exact congrArg (Quot.mk (CopshColimRel D _)) (Sigma.ext rfl (heq_of_eq ((D.obj p.1).copsh.map_comp g f p.2)))
  }
  cyl c d x :=
    Quot.lift (fun p => (D.obj p.1).cyl c d (x.1 p.1) p.2) (by
      intro p1 p2 hr
      cases hr with
      | step u y =>
        dsimp only
        rw [← (D.map u).compat c d (x.1 _) y, x.2 u])
  cyl_left f x q := by
    induction q using Quot.ind with
    | _ p => exact (D.obj p.1).cyl_left f (x.1 p.1) p.2
  cyl_right g x q := by
    induction q using Quot.ind with
    | _ p => exact (D.obj p.1).cyl_right g (x.1 p.1) p.2

private def envLimCone {C J : SmallCat} (D : SFunctor J (EnvCat C)) : Cone D where
  pt := envLimObj D
  app j := {
    toPsh := { app := fun _ x => x.1 j, nat := fun _ _ => rfl }
    toCopsh := { app := fun d y => Quot.mk (CopshColimRel D d) ⟨j, y⟩, nat := fun _ _ => rfl }
    compat := fun _ _ _ _ => rfl
  }
  comm {j k} u := by
    apply isbellHom_ext
    · apply pshHom_ext; intro c x
      exact x.2 u
    · apply copshHom_ext; intro d y
      exact Quot.sound (CopshColimRel.step u y)

private theorem envLim_isLimit {C J : SmallCat} (D : SFunctor J (EnvCat C)) :
    IsLimit (envLimCone D) := by
  intro s
  let m : (EnvCat C).Hom s.pt (envLimObj D) := {
    toPsh := {
      app := fun c a => ⟨fun j => (s.app j).toPsh.app c a, fun {j k} u => by
        have h := congrArg (fun k0 : IsbellHom s.pt (D.obj k) => k0.toPsh.app c a) (s.comm u)
        exact h⟩
      nat := fun f a => Subtype.ext (funext (fun j => (s.app j).toPsh.nat f a))
    }
    toCopsh := {
      app := fun d => Quot.lift (fun p => (s.app p.1).toCopsh.app d p.2) (by
        intro p1 p2 hr
        cases hr with
        | step u y =>
          have h := congrArg (fun k0 : IsbellHom s.pt (D.obj _) => k0.toCopsh.app d y) (s.comm u)
          exact h)
      nat := fun g q => by
        induction q using Quot.ind with
        | _ p => exact (s.app p.1).toCopsh.nat g p.2
    }
    compat := fun c d a q => by
      induction q using Quot.ind with
      | _ p => exact (s.app p.1).compat c d a p.2
  }
  refine ⟨m, fun j => isbellHom_ext rfl rfl, fun m' hm' => ?_⟩
  apply isbellHom_ext
  · apply pshHom_ext; intro c a
    apply Subtype.ext; funext j
    exact congrArg (fun k0 : IsbellHom s.pt (D.obj j) => k0.toPsh.app c a) (hm' j)
  · apply copshHom_ext; intro d q
    induction q using Quot.ind with
    | _ p =>
      exact congrArg (fun k0 : IsbellHom s.pt (D.obj p.1) => k0.toCopsh.app d p.2) (hm' p.1)

private inductive PshColimRel {C J : SmallCat} (D : SFunctor J (EnvCat C)) (c : C.Obj) :
    (Σ j : J.Obj, (D.obj j).psh.obj c) -> (Σ j : J.Obj, (D.obj j).psh.obj c) -> Prop where
  | step {j k : J.Obj} (u : J.Hom j k) (x : (D.obj j).psh.obj c) :
      PshColimRel D c ⟨j, x⟩ ⟨k, (D.map u).toPsh.app c x⟩

private def envColimObj {C J : SmallCat} (D : SFunctor J (EnvCat C)) : IsbellObj C where
  psh := {
    obj := fun c => Quot (PshColimRel D c)
    map := fun {c1 c2} f =>
      Quot.lift (fun p => Quot.mk (PshColimRel D c1) ⟨p.1, (D.obj p.1).psh.map f p.2⟩) (by
        intro p1 p2 hr
        cases hr with
        | step u x =>
          dsimp only
          rw [← (D.map u).toPsh.nat f x]
          exact Quot.sound (PshColimRel.step u ((D.obj _).psh.map f x)))
    map_id := fun c q => by
      induction q using Quot.ind with
      | _ p =>
        exact congrArg (Quot.mk (PshColimRel D c)) (Sigma.ext rfl (heq_of_eq ((D.obj p.1).psh.map_id c p.2)))
    map_comp := fun g f q => by
      induction q using Quot.ind with
      | _ p =>
        exact congrArg (Quot.mk (PshColimRel D _)) (Sigma.ext rfl (heq_of_eq ((D.obj p.1).psh.map_comp g f p.2)))
  }
  copsh := {
    obj := fun d => { y : ∀ j : J.Obj, (D.obj j).copsh.obj d //
      ∀ {j k : J.Obj} (u : J.Hom j k), (D.map u).toCopsh.app d (y k) = y j }
    map := fun {d1 d2} g y =>
      ⟨fun j => (D.obj j).copsh.map g (y.1 j), fun {j k} u => by
        dsimp only; rw [(D.map u).toCopsh.nat g (y.1 k), y.2 u]⟩
    map_id := fun d y => Subtype.ext (funext (fun j => (D.obj j).copsh.map_id d (y.1 j)))
    map_comp := fun g f y => Subtype.ext (funext (fun j => (D.obj j).copsh.map_comp g f (y.1 j)))
  }
  cyl c d q y :=
    Quot.lift (fun p => (D.obj p.1).cyl c d p.2 (y.1 p.1)) (by
      intro p1 p2 hr
      cases hr with
      | step u x =>
        dsimp only
        rw [(D.map u).compat c d x (y.1 _), y.2 u]) q
  cyl_left f q y := by
    induction q using Quot.ind with
    | _ p => exact (D.obj p.1).cyl_left f p.2 (y.1 p.1)
  cyl_right g q y := by
    induction q using Quot.ind with
    | _ p => exact (D.obj p.1).cyl_right g p.2 (y.1 p.1)

private def envColimCocone {C J : SmallCat} (D : SFunctor J (EnvCat C)) : Cocone D where
  pt := envColimObj D
  app j := {
    toPsh := { app := fun c x => Quot.mk (PshColimRel D c) ⟨j, x⟩, nat := fun _ _ => rfl }
    toCopsh := { app := fun _ y => y.1 j, nat := fun _ _ => rfl }
    compat := fun _ _ _ _ => rfl
  }
  comm {j k} u := by
    apply isbellHom_ext
    · apply pshHom_ext; intro c x
      exact (Quot.sound (PshColimRel.step u x)).symm
    · apply copshHom_ext; intro d y
      exact y.2 u

private theorem envColim_isColimit {C J : SmallCat} (D : SFunctor J (EnvCat C)) :
    IsColimit (envColimCocone D) := by
  intro s
  let m : (EnvCat C).Hom (envColimObj D) s.pt := {
    toPsh := {
      app := fun c => Quot.lift (fun p => (s.app p.1).toPsh.app c p.2) (by
        intro p1 p2 hr
        cases hr with
        | step u x =>
          have h := congrArg (fun k0 : IsbellHom (D.obj _) s.pt => k0.toPsh.app c x) (s.comm u)
          exact h.symm)
      nat := fun f q => by
        induction q using Quot.ind with
        | _ p => exact (s.app p.1).toPsh.nat f p.2
    }
    toCopsh := {
      app := fun d b => ⟨fun j => (s.app j).toCopsh.app d b, fun {j k} u => by
        have h := congrArg (fun k0 : IsbellHom (D.obj j) s.pt => k0.toCopsh.app d b) (s.comm u)
        exact h⟩
      nat := fun g b => Subtype.ext (funext (fun j => (s.app j).toCopsh.nat g b))
    }
    compat := fun c d q b => by
      induction q using Quot.ind with
      | _ p => exact (s.app p.1).compat c d p.2 b
  }
  refine ⟨m, fun j => isbellHom_ext rfl rfl, fun m' hm' => ?_⟩
  apply isbellHom_ext
  · apply pshHom_ext; intro c q
    induction q using Quot.ind with
    | _ p =>
      exact congrArg (fun k0 : IsbellHom (D.obj p.1) s.pt => k0.toPsh.app c p.2) (hm' p.1)
  · apply copshHom_ext; intro d b
    apply Subtype.ext; funext j
    exact congrArg (fun k0 : IsbellHom (D.obj j) s.pt => k0.toCopsh.app d b) (hm' j)

private theorem env_isBicomplete (C : SmallCat) : IsBicomplete (EnvCat C) :=
  ⟨fun _ D => ⟨envLimCone D, envLim_isLimit D⟩,
   fun _ D => ⟨envColimCocone D, envColim_isColimit D⟩⟩

private theorem env_orthFactSys (C : SmallCat) :
    IsOrthFactSys (C := EnvCat C)
      (fun f => IsIso (C := PshCat C) f.toPsh)
      (fun f => IsIso (C := CopshOpCat C) f.toCopsh) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Isos lie in both E and M
    intro X Y f ⟨g, hgf, hfg⟩
    exact ⟨⟨g.toPsh, congrArg IsbellHom.toPsh hgf, congrArg IsbellHom.toPsh hfg⟩,
           ⟨g.toCopsh, congrArg IsbellHom.toCopsh hgf, congrArg IsbellHom.toCopsh hfg⟩⟩
  · -- E closed under composition
    intro X Y Z g f ⟨gi, hgi1, hgi2⟩ ⟨fi, hfi1, hfi2⟩
    refine ⟨(PshCat C).comp fi gi, ?_, ?_⟩
    · rw [(PshCat C).comp_assoc, ← (PshCat C).comp_assoc gi, hgi1, (PshCat C).id_comp, hfi1]
    · rw [(PshCat C).comp_assoc, ← (PshCat C).comp_assoc f.toPsh, hfi2, (PshCat C).id_comp, hgi2]
  · -- M closed under composition
    intro X Y Z g f ⟨gi, hgi1, hgi2⟩ ⟨fi, hfi1, hfi2⟩
    refine ⟨(CopshOpCat C).comp fi gi, ?_, ?_⟩
    · rw [(CopshOpCat C).comp_assoc, ← (CopshOpCat C).comp_assoc gi, hgi1, (CopshOpCat C).id_comp, hfi1]
    · rw [(CopshOpCat C).comp_assoc, ← (CopshOpCat C).comp_assoc f.toCopsh, hfi2, (CopshOpCat C).id_comp, hgi2]
  · -- Canonical cylinder factorization A --(id, f.toCopsh)--> Z --(f.toPsh, id)--> B
    intro A B f
    let Z : IsbellObj C := {
      psh := A.psh
      copsh := B.copsh
      cyl := fun c d x y => B.cyl c d (f.toPsh.app c x) y
      cyl_left := fun u x y => by
        rw [f.toPsh.nat u x]
        exact B.cyl_left u (f.toPsh.app _ x) y
      cyl_right := fun v x y => B.cyl_right v (f.toPsh.app _ x) y
    }
    let e : IsbellHom A Z := {
      toPsh := (PshCat C).id A.psh
      toCopsh := f.toCopsh
      compat := fun c d x y => f.compat c d x y
    }
    let m : IsbellHom Z B := {
      toPsh := f.toPsh
      toCopsh := (CopshOpCat C).id B.copsh
      compat := fun _ _ _ _ => rfl
    }
    refine ⟨Z, e, m, ⟨(PshCat C).id A.psh, rfl, rfl⟩, ⟨(CopshOpCat C).id B.copsh, rfl, rfl⟩, ?_⟩
    exact isbellHom_ext rfl rfl
  · -- Unique diagonal lifting
    intro A B X Y e m u v ⟨eInv, he1, he2⟩ ⟨mInv, hm1, hm2⟩ hsq
    let dPsh : PshHom B.psh X.psh := (PshCat C).comp u.toPsh eInv
    let dCopsh : CopshHom X.copsh B.copsh := (CopshOpCat C).comp mInv v.toCopsh
    have hcompat : ∀ (c d : C.Obj) (b : B.psh.obj c) (x : X.copsh.obj d),
        X.cyl c d (dPsh.app c b) x = B.cyl c d b (dCopsh.app d x) := by
      intro c d b x
      let a : A.psh.obj c := eInv.app c b
      let y : Y.copsh.obj d := mInv.app d x
      have heb : e.toPsh.app c a = b := congrArg (fun h : PshHom B.psh B.psh => h.app c b) he2
      have hmx : m.toCopsh.app d y = x := congrArg (fun h : CopshHom X.copsh X.copsh => h.app d x) hm1
      have hsqP : m.toPsh.app c (u.toPsh.app c a) = v.toPsh.app c (e.toPsh.app c a) :=
        congrArg (fun h : IsbellHom A Y => h.toPsh.app c a) hsq
      change X.cyl c d (u.toPsh.app c a) x = B.cyl c d b (v.toCopsh.app d y)
      rw [← hmx, ← m.compat c d (u.toPsh.app c a) y, hsqP, heb, v.compat c d b y]
    let d : IsbellHom B X := { toPsh := dPsh, toCopsh := dCopsh, compat := hcompat }
    have hde : (EnvCat C).comp d e = u := by
      apply isbellHom_ext
      · change (PshCat C).comp ((PshCat C).comp u.toPsh eInv) e.toPsh = u.toPsh
        rw [(PshCat C).comp_assoc, he1, (PshCat C).comp_id]
      · apply copshHom_ext; intro d0 x
        let y : Y.copsh.obj d0 := mInv.app d0 x
        have hmx : m.toCopsh.app d0 y = x := congrArg (fun h : CopshHom X.copsh X.copsh => h.app d0 x) hm1
        have hsqC : u.toCopsh.app d0 (m.toCopsh.app d0 y) = e.toCopsh.app d0 (v.toCopsh.app d0 y) :=
          congrArg (fun h : IsbellHom A Y => h.toCopsh.app d0 y) hsq
        change e.toCopsh.app d0 (v.toCopsh.app d0 y) = u.toCopsh.app d0 x
        rw [← hsqC, hmx]
    have hmd : (EnvCat C).comp m d = v := by
      apply isbellHom_ext
      · apply pshHom_ext; intro c b
        let a : A.psh.obj c := eInv.app c b
        have heb : e.toPsh.app c a = b := congrArg (fun h : PshHom B.psh B.psh => h.app c b) he2
        have hsqP : m.toPsh.app c (u.toPsh.app c a) = v.toPsh.app c (e.toPsh.app c a) :=
          congrArg (fun h : IsbellHom A Y => h.toPsh.app c a) hsq
        change m.toPsh.app c (u.toPsh.app c a) = v.toPsh.app c b
        rw [hsqP, heb]
      · change (CopshOpCat C).comp m.toCopsh ((CopshOpCat C).comp mInv v.toCopsh) = v.toCopsh
        rw [← (CopshOpCat C).comp_assoc, hm2, (CopshOpCat C).id_comp]
    refine ⟨d, hde, hmd, fun d' hd'1 hd'2 => ?_⟩
    apply isbellHom_ext
    · have hp : (PshCat C).comp d'.toPsh e.toPsh = u.toPsh := congrArg IsbellHom.toPsh hd'1
      calc d'.toPsh = (PshCat C).comp d'.toPsh ((PshCat C).id B.psh) := rfl
        _ = (PshCat C).comp d'.toPsh ((PshCat C).comp e.toPsh eInv) := by rw [he2]
        _ = (PshCat C).comp ((PshCat C).comp d'.toPsh e.toPsh) eInv := rfl
        _ = dPsh := by rw [hp]
    · have hc : (CopshOpCat C).comp m.toCopsh d'.toCopsh = v.toCopsh := congrArg IsbellHom.toCopsh hd'2
      calc d'.toCopsh = (CopshOpCat C).comp ((CopshOpCat C).id X.copsh) d'.toCopsh := rfl
        _ = (CopshOpCat C).comp ((CopshOpCat C).comp mInv m.toCopsh) d'.toCopsh := by rw [hm1]
        _ = (CopshOpCat C).comp mInv ((CopshOpCat C).comp m.toCopsh d'.toCopsh) := rfl
        _ = dCopsh := by rw [hc]

/-! ## Section 3: Part 3 (Canonical Comparison Functor B(C) -> Env(C)) -/

private theorem part3_proof (C : SmallCat) (B : LargeCat) (b : SFunctor C B)
    (hB : IsFreeBicompletion C B b) :
    (∃ Phi : LFunctor B (EnvCat C),
      PreservesSmallLimits Phi ∧
      PreservesSmallColimits Phi ∧
      Nonempty (SNatIso (SFunctor.postcomp Phi b) (isbellEmbed C))) ∧
    (∀ (Phi1 Phi2 : LFunctor B (EnvCat C)),
      PreservesSmallLimits Phi1 -> PreservesSmallColimits Phi1 ->
      Nonempty (SNatIso (SFunctor.postcomp Phi1 b) (isbellEmbed C)) ->
      PreservesSmallLimits Phi2 -> PreservesSmallColimits Phi2 ->
      Nonempty (SNatIso (SFunctor.postcomp Phi2 b) (isbellEmbed C)) ->
      Nonempty (LNatIso Phi1 Phi2)) :=
  hB.2 (EnvCat C) (env_isBicomplete C) (isbellEmbed C)

/-! ## Section 4: Part 4 (Set Bicompleteness, Env(1) Isomorphisms, and No-Factorization / Non-Equivalence) -/

private inductive SetColimRel {J : SmallCat} (D : SFunctor J setCat) :
    (Σ j : J.Obj, D.obj j) -> (Σ j : J.Obj, D.obj j) -> Prop where
  | step {j k : J.Obj} (u : J.Hom j k) (x : D.obj j) :
      SetColimRel D ⟨j, x⟩ ⟨k, D.map u x⟩

private theorem setCat_isBicomplete : IsBicomplete setCat := by
  constructor
  · intro J D
    let limObj : Type := { x : ∀ j : J.Obj, D.obj j // ∀ {j k : J.Obj} (u : J.Hom j k), D.map u (x j) = x k }
    let c : Cone D := {
      pt := limObj
      app := fun j x => x.1 j
      comm := fun u => funext (fun x => x.2 u)
    }
    refine ⟨c, fun s => ?_⟩
    let m : s.pt -> limObj := fun a => ⟨fun j => s.app j a, fun {j k} u => congrFun (s.comm u) a⟩
    refine ⟨m, fun _ => rfl, fun m' hm' => ?_⟩
    funext a; apply Subtype.ext; funext j
    exact congrFun (hm' j) a
  · intro J D
    let colimObj : Type := Quot (SetColimRel D)
    let c : Cocone D := {
      pt := colimObj
      app := fun j x => Quot.mk (SetColimRel D) ⟨j, x⟩
      comm := fun u => funext (fun x => (Quot.sound (SetColimRel.step u x)).symm)
    }
    refine ⟨c, fun s => ?_⟩
    let m : colimObj -> s.pt := Quot.lift (fun p => s.app p.1 p.2) (by
      intro p1 p2 hr
      cases hr with
      | step u x => exact (congrFun (s.comm u) x).symm)
    refine ⟨m, fun _ => rfl, fun m' hm' => ?_⟩
    funext q
    induction q using Quot.ind with
    | _ p => exact congrFun (hm' p.1) p.2

private def unitEnvObj (X Y : Type) : IsbellObj unitCat where
  psh := { obj := fun _ => X, map := fun _ x => x, map_id := fun _ _ => rfl, map_comp := fun _ _ _ => rfl }
  copsh := { obj := fun _ => Y, map := fun _ y => y, map_id := fun _ _ => rfl, map_comp := fun _ _ _ => rfl }
  cyl _ _ _ _ := ()
  cyl_left _ _ _ := rfl
  cyl_right _ _ _ := rfl

private def env1Terminal : IsbellObj unitCat := unitEnvObj Unit Empty
private def env1Initial : IsbellObj unitCat := unitEnvObj Empty Unit
private def env1Sum : IsbellObj unitCat := unitEnvObj (Unit ⊕ Unit) Empty
private def env1Prod : IsbellObj unitCat := unitEnvObj Empty (Unit ⊕ Unit)

private theorem env1Terminal_isTerminal : IsTerminal (C := EnvCat unitCat) env1Terminal := by
  intro A
  let t : IsbellHom A env1Terminal := {
    toPsh := { app := fun _ _ => (), nat := fun _ _ => rfl }
    toCopsh := { app := fun _ y => Empty.elim y, nat := fun _ y => Empty.elim y }
    compat := fun _ _ _ _ => rfl
  }
  refine ⟨t, fun t' => ?_⟩
  apply isbellHom_ext
  · apply pshHom_ext; intro _ _; rfl
  · apply copshHom_ext; intro _ y; exact Empty.elim y

private theorem env1Initial_isInitial : IsInitial (C := EnvCat unitCat) env1Initial := by
  intro A
  let t : IsbellHom env1Initial A := {
    toPsh := { app := fun _ x => Empty.elim x, nat := fun _ x => Empty.elim x }
    toCopsh := { app := fun _ _ => (), nat := fun _ _ => rfl }
    compat := fun _ _ _ _ => rfl
  }
  refine ⟨t, fun t' => ?_⟩
  apply isbellHom_ext
  · apply pshHom_ext; intro _ x; exact Empty.elim x
  · apply copshHom_ext; intro _ _; rfl

private def env1Sum_inl1 : (EnvCat unitCat).Hom ((isbellEmbed unitCat).obj ()) env1Sum where
  toPsh := { app := fun _ _ => Sum.inl (), nat := fun _ _ => rfl }
  toCopsh := { app := fun _ y => Empty.elim y, nat := fun _ y => Empty.elim y }
  compat := fun _ _ _ _ => rfl

private def env1Sum_inr1 : (EnvCat unitCat).Hom env1Terminal env1Sum where
  toPsh := { app := fun _ _ => Sum.inr (), nat := fun _ _ => rfl }
  toCopsh := { app := fun _ y => Empty.elim y, nat := fun _ y => Empty.elim y }
  compat := fun _ _ _ _ => rfl

private def env1Sum_inl2 : (EnvCat unitCat).Hom env1Terminal env1Sum where
  toPsh := { app := fun _ _ => Sum.inl (), nat := fun _ _ => rfl }
  toCopsh := { app := fun _ y => Empty.elim y, nat := fun _ y => Empty.elim y }
  compat := fun _ _ _ _ => rfl

private def env1Sum_inr2 : (EnvCat unitCat).Hom env1Terminal env1Sum where
  toPsh := { app := fun _ _ => Sum.inr (), nat := fun _ _ => rfl }
  toCopsh := { app := fun _ y => Empty.elim y, nat := fun _ y => Empty.elim y }
  compat := fun _ _ _ _ => rfl

private theorem env1Sum_isBinCoprod1 :
    IsBinCoprod (C := EnvCat unitCat) ((isbellEmbed unitCat).obj ()) env1Terminal env1Sum env1Sum_inl1 env1Sum_inr1 := by
  intro X f g
  let h : IsbellHom env1Sum X := {
    toPsh := {
      app := fun u s => match s with | Sum.inl _ => f.toPsh.app u () | Sum.inr _ => g.toPsh.app u ()
      nat := fun {c1 c2} _ s => by
        cases c1; cases c2; cases s
        · exact f.toPsh.nat () ()
        · exact g.toPsh.nat () ()
    }
    toCopsh := {
      app := fun u y => g.toCopsh.app u y
      nat := fun _ _ => g.toCopsh.nat () _
    }
    compat := fun _ _ _ _ => rfl
  }
  refine ⟨h, ?_, ?_, ?_⟩
  · apply isbellHom_ext
    · apply pshHom_ext; intro u a; cases u; cases a; rfl
    · apply copshHom_ext; intro u y; cases u; rfl
  · apply isbellHom_ext
    · apply pshHom_ext; intro u a; cases u; cases a; rfl
    · apply copshHom_ext; intro u y; exact Empty.elim (g.toCopsh.app u y)
  · intro h' hh1 hh2
    apply isbellHom_ext
    · apply pshHom_ext; intro u s
      cases u; cases s with
      | inl a =>
        cases a
        exact congrArg (fun k : IsbellHom ((isbellEmbed unitCat).obj ()) X => k.toPsh.app () ()) hh1
      | inr a =>
        cases a
        exact congrArg (fun k : IsbellHom env1Terminal X => k.toPsh.app () ()) hh2
    · apply copshHom_ext; intro u y
      exact Empty.elim (h'.toCopsh.app u y)

private theorem env1Sum_isBinCoprod2 :
    IsBinCoprod (C := EnvCat unitCat) env1Terminal env1Terminal env1Sum env1Sum_inl2 env1Sum_inr2 := by
  intro X f g
  let h : IsbellHom env1Sum X := {
    toPsh := {
      app := fun u s => match s with | Sum.inl _ => f.toPsh.app u () | Sum.inr _ => g.toPsh.app u ()
      nat := fun {c1 c2} _ s => by
        cases c1; cases c2; cases s
        · exact f.toPsh.nat () ()
        · exact g.toPsh.nat () ()
    }
    toCopsh := {
      app := fun u y => g.toCopsh.app u y
      nat := fun _ _ => g.toCopsh.nat () _
    }
    compat := fun _ _ _ _ => rfl
  }
  refine ⟨h, ?_, ?_, ?_⟩
  · apply isbellHom_ext
    · apply pshHom_ext; intro u a; cases u; cases a; rfl
    · apply copshHom_ext; intro u y; exact Empty.elim (f.toCopsh.app u y)
  · apply isbellHom_ext
    · apply pshHom_ext; intro u a; cases u; cases a; rfl
    · apply copshHom_ext; intro u y; exact Empty.elim (g.toCopsh.app u y)
  · intro h' hh1 hh2
    apply isbellHom_ext
    · apply pshHom_ext; intro u s
      cases u; cases s with
      | inl a =>
        cases a
        exact congrArg (fun k : IsbellHom env1Terminal X => k.toPsh.app () ()) hh1
      | inr a =>
        cases a
        exact congrArg (fun k : IsbellHom env1Terminal X => k.toPsh.app () ()) hh2
    · apply copshHom_ext; intro u y
      exact Empty.elim (h'.toCopsh.app u y)

private def env1Prod_fst1 : (EnvCat unitCat).Hom env1Prod ((isbellEmbed unitCat).obj ()) where
  toPsh := { app := fun _ x => Empty.elim x, nat := fun _ x => Empty.elim x }
  toCopsh := { app := fun _ _ => Sum.inl (), nat := fun _ _ => rfl }
  compat := fun _ _ _ _ => rfl

private def env1Prod_snd1 : (EnvCat unitCat).Hom env1Prod env1Initial where
  toPsh := { app := fun _ x => Empty.elim x, nat := fun _ x => Empty.elim x }
  toCopsh := { app := fun _ _ => Sum.inr (), nat := fun _ _ => rfl }
  compat := fun _ _ _ _ => rfl

private def env1Prod_fst2 : (EnvCat unitCat).Hom env1Prod env1Initial where
  toPsh := { app := fun _ x => Empty.elim x, nat := fun _ x => Empty.elim x }
  toCopsh := { app := fun _ _ => Sum.inl (), nat := fun _ _ => rfl }
  compat := fun _ _ _ _ => rfl

private def env1Prod_snd2 : (EnvCat unitCat).Hom env1Prod env1Initial where
  toPsh := { app := fun _ x => Empty.elim x, nat := fun _ x => Empty.elim x }
  toCopsh := { app := fun _ _ => Sum.inr (), nat := fun _ _ => rfl }
  compat := fun _ _ _ _ => rfl

private theorem env1Prod_isBinProd1 :
    IsBinProd (C := EnvCat unitCat) ((isbellEmbed unitCat).obj ()) env1Initial env1Prod env1Prod_fst1 env1Prod_snd1 := by
  intro X f g
  let h : IsbellHom X env1Prod := {
    toPsh := {
      app := fun u x => g.toPsh.app u x
      nat := fun _ _ => g.toPsh.nat () _
    }
    toCopsh := {
      app := fun u s => match s with | Sum.inl _ => f.toCopsh.app u () | Sum.inr _ => g.toCopsh.app u ()
      nat := fun {c1 c2} _ s => by
        cases c1; cases c2; cases s
        · exact f.toCopsh.nat () ()
        · exact g.toCopsh.nat () ()
    }
    compat := fun _ _ _ _ => rfl
  }
  refine ⟨h, ?_, ?_, ?_⟩
  · apply isbellHom_ext
    · apply pshHom_ext; intro u x; exact Empty.elim (g.toPsh.app u x)
    · apply copshHom_ext; intro u b; cases u; cases b; rfl
  · apply isbellHom_ext
    · apply pshHom_ext; intro u x; exact Empty.elim (g.toPsh.app u x)
    · apply copshHom_ext; intro u b; cases u; cases b; rfl
  · intro h' hh1 hh2
    apply isbellHom_ext
    · apply pshHom_ext; intro u x; exact Empty.elim (h'.toPsh.app u x)
    · apply copshHom_ext; intro u s
      cases u; cases s with
      | inl b =>
        cases b
        exact congrArg (fun k : IsbellHom X ((isbellEmbed unitCat).obj ()) => k.toCopsh.app () ()) hh1
      | inr b =>
        cases b
        exact congrArg (fun k : IsbellHom X env1Initial => k.toCopsh.app () ()) hh2

private theorem env1Prod_isBinProd2 :
    IsBinProd (C := EnvCat unitCat) env1Initial env1Initial env1Prod env1Prod_fst2 env1Prod_snd2 := by
  intro X f g
  let h : IsbellHom X env1Prod := {
    toPsh := {
      app := fun u x => g.toPsh.app u x
      nat := fun _ _ => g.toPsh.nat () _
    }
    toCopsh := {
      app := fun u s => match s with | Sum.inl _ => f.toCopsh.app u () | Sum.inr _ => g.toCopsh.app u ()
      nat := fun {c1 c2} _ s => by
        cases c1; cases c2; cases s
        · exact f.toCopsh.nat () ()
        · exact g.toCopsh.nat () ()
    }
    compat := fun _ _ _ _ => rfl
  }
  refine ⟨h, ?_, ?_, ?_⟩
  · apply isbellHom_ext
    · apply pshHom_ext; intro u x; exact Empty.elim (f.toPsh.app u x)
    · apply copshHom_ext; intro u b; cases u; cases b; rfl
  · apply isbellHom_ext
    · apply pshHom_ext; intro u x; exact Empty.elim (g.toPsh.app u x)
    · apply copshHom_ext; intro u b; cases u; cases b; rfl
  · intro h' hh1 hh2
    apply isbellHom_ext
    · apply pshHom_ext; intro u x; exact Empty.elim (h'.toPsh.app u x)
    · apply copshHom_ext; intro u s
      cases u; cases s with
      | inl b =>
        cases b
        exact congrArg (fun k : IsbellHom X env1Initial => k.toCopsh.app () ()) hh1
      | inr b =>
        cases b
        exact congrArg (fun k : IsbellHom X env1Initial => k.toCopsh.app () ()) hh2

private theorem no_functor_env1_to_set :
    ¬ ∃ G : LFunctor (EnvCat unitCat) setCat,
      PreservesTerminal G ∧ PreservesBinCoprod G ∧
      Nonempty (Iso (G.obj ((isbellEmbed unitCat).obj ())) Empty) := by
  rintro ⟨G, hTerm, hCop, ⟨isoE⟩⟩
  have hGT : IsTerminal (C := setCat) (G.obj env1Terminal) := hTerm env1Terminal env1Terminal_isTerminal
  have hGS1 : IsBinCoprod (C := setCat)
      (G.obj ((isbellEmbed unitCat).obj ())) (G.obj env1Terminal) (G.obj env1Sum)
      (G.map env1Sum_inl1) (G.map env1Sum_inr1) :=
    hCop _ _ _ _ _ env1Sum_isBinCoprod1
  have hGS2 : IsBinCoprod (C := setCat)
      (G.obj env1Terminal) (G.obj env1Terminal) (G.obj env1Sum)
      (G.map env1Sum_inl2) (G.map env1Sum_inr2) :=
    hCop _ _ _ _ _ env1Sum_isBinCoprod2
  -- Extract the unique element t0 of G.obj env1Terminal
  rcases hGT Unit with ⟨uToT, huUniq⟩
  let t0 : G.obj env1Terminal := uToT ()
  have hT_sub : ∀ t : G.obj env1Terminal, t = t0 := fun t =>
    congrFun (huUniq (fun _ => t)) ()
  -- From hGS2 with Bool, G.map env1Sum_inl2 t0 != G.map env1Sum_inr2 t0
  rcases hGS2 Bool (fun _ => true) (fun _ => false) with ⟨hBool, hb1, hb2, _⟩
  have hne : G.map env1Sum_inl2 t0 ≠ G.map env1Sum_inr2 t0 := by
    intro heq
    have h1 : hBool (G.map env1Sum_inl2 t0) = true := congrFun hb1 t0
    have h2 : hBool (G.map env1Sum_inr2 t0) = false := congrFun hb2 t0
    rw [heq, h2] at h1
    cases h1
  -- From hGS1 with G.obj env1Sum, every element equals G.map env1Sum_inr1 t0
  let constPt : G.obj env1Sum -> G.obj env1Sum := fun _ => G.map env1Sum_inr1 t0
  rcases hGS1 (G.obj env1Sum) (G.map env1Sum_inl1) (G.map env1Sum_inr1) with ⟨hId, _, _, hUniq⟩
  have heq1 : (fun z : G.obj env1Sum => z) = hId :=
    hUniq (fun z => z) rfl rfl
  have heq2 : constPt = hId :=
    hUniq constPt
      (funext (fun a => Empty.elim (isoE.hom a)))
      (funext (fun t => by dsimp only [setCat, constPt]; rw [hT_sub t]))
  have hsub : ∀ z1 z2 : G.obj env1Sum, z1 = z2 := by
    intro z1 z2
    have h1 : z1 = constPt z1 := congrFun (heq1.trans heq2.symm) z1
    have h2 : z2 = constPt z2 := congrFun (heq1.trans heq2.symm) z2
    exact h1.trans h2.symm
  exact hne (hsub _ _)

/-! ### Preservation of Terminal Objects and Binary Coproducts by Continuous/Cocontinuous Functors and Equivalences -/

private def emptySmallCat : SmallCat where
  Obj := Empty
  Hom a _ := Empty.elim a
  id a := Empty.elim a
  comp {a _ _} _ _ := Empty.elim a
  id_comp {a _} _ := Empty.elim a
  comp_id {a _} _ := Empty.elim a
  comp_assoc {a _ _ _} _ _ _ := Empty.elim a

private def boolSmallCat : SmallCat where
  Obj := Bool
  Hom b1 b2 := PLift (b1 = b2)
  id _ := ⟨rfl⟩
  comp g f := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

private theorem preservesTerminal_of_limits {C D : LargeCat} {G : LFunctor C D}
    (hG : PreservesSmallLimits G) : PreservesTerminal G := by
  intro T hT
  let F : SFunctor emptySmallCat C := {
    obj := fun a => Empty.elim a
    map := fun {a _} _ => Empty.elim a
    map_id := fun a => Empty.elim a
    map_comp := fun {a _ _} _ _ => Empty.elim a
  }
  let c : Cone F := {
    pt := T
    app := fun a => Empty.elim a
    comm := fun {a _} _ => Empty.elim a
  }
  have hc : IsLimit c := fun s => by
    rcases hT s.pt with ⟨t, ht⟩
    exact ⟨t, fun a => Empty.elim a, fun m' _ => ht m'⟩
  have hGc : IsLimit (mapCone G c) := hG emptySmallCat F c hc
  intro X
  let s : Cone (SFunctor.postcomp G F) := {
    pt := X
    app := fun a => Empty.elim a
    comm := fun {a _} _ => Empty.elim a
  }
  rcases hGc s with ⟨m, _, hmUniq⟩
  exact ⟨m, fun m' => hmUniq m' (fun a => Empty.elim a)⟩

private theorem preservesBinCoprod_of_colimits {C D : LargeCat} {G : LFunctor C D}
    (hG : PreservesSmallColimits G) : PreservesBinCoprod G := by
  intro A B S inl inr hS
  let F : SFunctor boolSmallCat C := {
    obj := fun b => match b with | false => A | true => B
    map := fun {b1 b2} u => by cases u.down; exact C.id _
    map_id := fun b => by cases b <;> rfl
    map_comp := fun {b1 b2 b3} g f => by
      cases f.down; cases g.down; cases b1
      · exact (C.id_comp (C.id A)).symm
      · exact (C.id_comp (C.id B)).symm
  }
  let c : Cocone F := {
    pt := S
    app := fun b => match b with | false => inl | true => inr
    comm := fun {b1 b2} u => by
      cases u.down; cases b1
      · exact C.comp_id inl
      · exact C.comp_id inr
  }
  have hc : IsColimit c := fun s => by
    rcases hS s.pt (s.app false) (s.app true) with ⟨h, h1, h2, hUniq⟩
    refine ⟨h, fun b => by cases b; exact h1; exact h2, fun h' hh' => hUniq h' (hh' false) (hh' true)⟩
  have hGc : IsColimit (mapCocone G c) := hG boolSmallCat F c hc
  intro X f g
  let s : Cocone (SFunctor.postcomp G F) := {
    pt := X
    app := fun b => match b with | false => f | true => g
    comm := fun {b1 b2} u => by
      cases u.down; cases b1
      · dsimp only [SFunctor.postcomp, F]; rw [G.map_id, D.comp_id]
      · dsimp only [SFunctor.postcomp, F]; rw [G.map_id, D.comp_id]
  }
  rcases hGc s with ⟨m, hm, hmUniq⟩
  exact ⟨m, hm false, hm true, fun m' hm1 hm2 => hmUniq m' (fun b => by cases b; exact hm1; exact hm2)⟩

private theorem preservesTerminal_of_equiv {C D : LargeCat} {F : LFunctor C D} {G : LFunctor D C}
    (eta : LNatIso (LFunctor.comp G F) (LFunctor.id C))
    (eps : LNatIso (LFunctor.comp F G) (LFunctor.id D)) :
    PreservesTerminal G := by
  intro T hT X
  rcases hT (F.obj X) with ⟨t, ht⟩
  let m : C.Hom X (G.obj T) := C.comp (G.map t) (eta.inv X)
  refine ⟨m, fun m' => ?_⟩
  -- F is faithful via eta
  have hF_faith : ∀ {A B : C.Obj} (f1 f2 : C.Hom A B), F.map f1 = F.map f2 -> f1 = f2 := by
    intro A B f1 f2 hff
    have hn1 := eta.naturality f1
    have hn2 := eta.naturality f2
    have hgf : (LFunctor.comp G F).map f1 = (LFunctor.comp G F).map f2 := congrArg G.map hff
    have heq : C.comp f1 (eta.hom A) = C.comp f2 (eta.hom A) := by
      rw [← hn1, hgf, hn2]
    calc f1 = C.comp f1 (C.id A) := (C.comp_id f1).symm
      _ = C.comp f1 (C.comp (eta.hom A) (eta.inv A)) := by rw [eta.inv_hom A]
      _ = C.comp (C.comp f1 (eta.hom A)) (eta.inv A) := (C.comp_assoc _ _ _).symm
      _ = C.comp (C.comp f2 (eta.hom A)) (eta.inv A) := by rw [heq]
      _ = C.comp f2 (C.comp (eta.hom A) (eta.inv A)) := C.comp_assoc _ _ _
      _ = C.comp f2 (C.id A) := by rw [eta.inv_hom A]
      _ = f2 := C.comp_id f2
  apply hF_faith
  -- In D, both F.map m' and F.map m have same postcomp with eps.hom T (which is iso!)
  have h1' : D.comp (eps.hom T) (F.map m') = t := ht _
  have h2' : D.comp (eps.hom T) (F.map m) = t := ht _
  have heq : D.comp (eps.hom T) (F.map m') = D.comp (eps.hom T) (F.map m) := h1'.trans h2'.symm
  calc F.map m' = D.comp (D.id (F.obj (G.obj T))) (F.map m') := (D.id_comp _).symm
    _ = D.comp (D.comp (eps.inv T) (eps.hom T)) (F.map m') := by rw [eps.hom_inv T]
    _ = D.comp (eps.inv T) (D.comp (eps.hom T) (F.map m')) := D.comp_assoc _ _ _
    _ = D.comp (eps.inv T) (D.comp (eps.hom T) (F.map m)) := by rw [heq]
    _ = D.comp (D.comp (eps.inv T) (eps.hom T)) (F.map m) := (D.comp_assoc _ _ _).symm
    _ = D.comp (D.id (F.obj (G.obj T))) (F.map m) := by rw [eps.hom_inv T]
    _ = F.map m := D.id_comp _

private theorem preservesBinCoprod_of_equiv {C D : LargeCat} {F : LFunctor C D} {G : LFunctor D C}
    (eta : LNatIso (LFunctor.comp G F) (LFunctor.id C))
    (eps : LNatIso (LFunctor.comp F G) (LFunctor.id D)) :
    PreservesBinCoprod G := by
  have hF_faith : ∀ {A B : C.Obj} (f1 f2 : C.Hom A B), F.map f1 = F.map f2 -> f1 = f2 := by
    intro A B f1 f2 hff
    have hn1 := eta.naturality f1
    have hn2 := eta.naturality f2
    have hgf : (LFunctor.comp G F).map f1 = (LFunctor.comp G F).map f2 := congrArg G.map hff
    have heq : C.comp f1 (eta.hom A) = C.comp f2 (eta.hom A) := by rw [← hn1, hgf, hn2]
    calc f1 = C.comp f1 (C.id A) := (C.comp_id f1).symm
      _ = C.comp f1 (C.comp (eta.hom A) (eta.inv A)) := by rw [eta.inv_hom A]
      _ = C.comp (C.comp f1 (eta.hom A)) (eta.inv A) := (C.comp_assoc _ _ _).symm
      _ = C.comp (C.comp f2 (eta.hom A)) (eta.inv A) := by rw [heq]
      _ = C.comp f2 (C.comp (eta.hom A) (eta.inv A)) := C.comp_assoc _ _ _
      _ = C.comp f2 (C.id A) := by rw [eta.inv_hom A]
      _ = f2 := C.comp_id f2
  intro A B S inl inr hS X f g
  let fD : D.Hom A (F.obj X) := D.comp (F.map f) (eps.inv A)
  let gD : D.Hom B (F.obj X) := D.comp (F.map g) (eps.inv B)
  rcases hS (F.obj X) fD gD with ⟨hD, hhD1, hhD2, hDUniq⟩
  -- Clean triangle-free proof using ONLY that F is fully faithful and F(G Z) ~= Z via eps:
  have hF_pre : ∀ {P Q : C.Obj} (u : D.Hom (F.obj P) (F.obj Q)),
      ∃ v : C.Hom P Q, F.map v = u := by
    intro P Q u
    let v : C.Hom P Q := C.comp (eta.hom Q) (C.comp (G.map u) (eta.inv P))
    refine ⟨v, ?_⟩
    -- Prove F.map v = u by showing G.map (F.map v) = G.map u (and G is faithful via eps!)
    have hG_faith : ∀ {Y1 Y2 : D.Obj} (u1 u2 : D.Hom Y1 Y2), G.map u1 = G.map u2 -> u1 = u2 := by
      intro Y1 Y2 u1 u2 hgg
      have hn1 := eps.naturality u1
      have hn2 := eps.naturality u2
      have hfg : (LFunctor.comp F G).map u1 = (LFunctor.comp F G).map u2 := congrArg F.map hgg
      have heq : D.comp u1 (eps.hom Y1) = D.comp u2 (eps.hom Y1) := by rw [← hn1, hfg, hn2]
      calc u1 = D.comp u1 (D.id Y1) := (D.comp_id u1).symm
        _ = D.comp u1 (D.comp (eps.hom Y1) (eps.inv Y1)) := by rw [eps.inv_hom Y1]
        _ = D.comp (D.comp u1 (eps.hom Y1)) (eps.inv Y1) := (D.comp_assoc _ _ _).symm
        _ = D.comp (D.comp u2 (eps.hom Y1)) (eps.inv Y1) := by rw [heq]
        _ = D.comp u2 (D.comp (eps.hom Y1) (eps.inv Y1)) := D.comp_assoc _ _ _
        _ = D.comp u2 (D.id Y1) := by rw [eps.inv_hom Y1]
        _ = u2 := D.comp_id u2
    apply hG_faith
    have hnat := eta.naturality v
    change C.comp (eta.hom Q) (G.map (F.map v)) = C.comp v (eta.hom P) at hnat
    have hv : C.comp v (eta.hom P) = C.comp (eta.hom Q) (G.map u) := by
      dsimp only [v]
      rw [C.comp_assoc, C.comp_assoc, eta.hom_inv P, C.comp_id]
    have heq : C.comp (eta.hom Q) (G.map (F.map v)) = C.comp (eta.hom Q) (G.map u) := hnat.trans hv
    calc G.map (F.map v) = C.comp (C.id (G.obj (F.obj Q))) (G.map (F.map v)) := (C.id_comp _).symm
      _ = C.comp (C.comp (eta.inv Q) (eta.hom Q)) (G.map (F.map v)) := by rw [eta.hom_inv Q]
      _ = C.comp (eta.inv Q) (C.comp (eta.hom Q) (G.map (F.map v))) := C.comp_assoc _ _ _
      _ = C.comp (eta.inv Q) (C.comp (eta.hom Q) (G.map u)) := by rw [heq]
      _ = C.comp (C.comp (eta.inv Q) (eta.hom Q)) (G.map u) := (C.comp_assoc _ _ _).symm
      _ = C.comp (C.id (G.obj (F.obj Q))) (G.map u) := by rw [eta.hom_inv Q]
      _ = G.map u := C.id_comp _
  -- Now construct the copairing h' : G S -> X via hF_pre on (hD o eps.hom S)
  rcases hF_pre (D.comp hD (eps.hom S)) with ⟨hReal, hhReal⟩
  refine ⟨hReal, ?_, ?_, ?_⟩
  · apply hF_faith
    rw [F.map_comp, hhReal, D.comp_assoc]
    have hnat := eps.naturality inl
    change D.comp (eps.hom S) (F.map (G.map inl)) = D.comp inl (eps.hom A) at hnat
    rw [hnat, ← D.comp_assoc, hhD1]
    dsimp only [fD]
    rw [D.comp_assoc, eps.hom_inv A, D.comp_id]
  · apply hF_faith
    rw [F.map_comp, hhReal, D.comp_assoc]
    have hnat := eps.naturality inr
    change D.comp (eps.hom S) (F.map (G.map inr)) = D.comp inr (eps.hom B) at hnat
    rw [hnat, ← D.comp_assoc, hhD2]
    dsimp only [gD]
    rw [D.comp_assoc, eps.hom_inv B, D.comp_id]
  · intro m' hm1 hm2
    apply hF_faith
    have hmD : D.comp (F.map m') (eps.inv S) = hD := by
      apply hDUniq
      · have hnat : D.comp (eps.inv S) inl = D.comp (F.map (G.map inl)) (eps.inv A) := by
          have hn := eps.naturality inl
          change D.comp (eps.hom S) (F.map (G.map inl)) = D.comp inl (eps.hom A) at hn
          calc D.comp (eps.inv S) inl
              = D.comp (eps.inv S) (D.comp inl (D.id A)) := by rw [D.comp_id]
            _ = D.comp (eps.inv S) (D.comp inl (D.comp (eps.hom A) (eps.inv A))) := by rw [eps.inv_hom A]
            _ = D.comp (eps.inv S) (D.comp (D.comp inl (eps.hom A)) (eps.inv A)) := by rw [D.comp_assoc]
            _ = D.comp (eps.inv S) (D.comp (D.comp (eps.hom S) (F.map (G.map inl))) (eps.inv A)) := by rw [← hn]
            _ = D.comp (D.comp (eps.inv S) (eps.hom S)) (D.comp (F.map (G.map inl)) (eps.inv A)) := by
                rw [← D.comp_assoc, ← D.comp_assoc, D.comp_assoc]
            _ = D.comp (D.id _) (D.comp (F.map (G.map inl)) (eps.inv A)) := by rw [eps.hom_inv S]
            _ = D.comp (F.map (G.map inl)) (eps.inv A) := D.id_comp _
        rw [D.comp_assoc, hnat, ← D.comp_assoc, ← F.map_comp, hm1]
      · have hnat : D.comp (eps.inv S) inr = D.comp (F.map (G.map inr)) (eps.inv B) := by
          have hn := eps.naturality inr
          change D.comp (eps.hom S) (F.map (G.map inr)) = D.comp inr (eps.hom B) at hn
          calc D.comp (eps.inv S) inr
              = D.comp (eps.inv S) (D.comp inr (D.id B)) := by rw [D.comp_id]
            _ = D.comp (eps.inv S) (D.comp inr (D.comp (eps.hom B) (eps.inv B))) := by rw [eps.inv_hom B]
            _ = D.comp (eps.inv S) (D.comp (D.comp inr (eps.hom B)) (eps.inv B)) := by rw [D.comp_assoc]
            _ = D.comp (eps.inv S) (D.comp (D.comp (eps.hom S) (F.map (G.map inr))) (eps.inv B)) := by rw [← hn]
            _ = D.comp (D.comp (eps.inv S) (eps.hom S)) (D.comp (F.map (G.map inr)) (eps.inv B)) := by
                rw [← D.comp_assoc, ← D.comp_assoc, D.comp_assoc]
            _ = D.comp (D.id _) (D.comp (F.map (G.map inr)) (eps.inv B)) := by rw [eps.hom_inv S]
            _ = D.comp (F.map (G.map inr)) (eps.inv B) := D.id_comp _
        rw [D.comp_assoc, hnat, ← D.comp_assoc, ← F.map_comp, hm2]
    rw [hhReal, ← hmD, D.comp_assoc, eps.hom_inv S, D.comp_id]

private theorem part4d_proof (B : LargeCat) (b : SFunctor unitCat B)
    (hB : IsFreeBicompletion unitCat B b) :
    (¬ ∃ Psi : LFunctor (EnvCat unitCat) B,
      PreservesTerminal Psi ∧ PreservesBinCoprod Psi ∧
      Nonempty (SNatIso (SFunctor.postcomp Psi (isbellEmbed unitCat)) b)) ∧
    (∀ Phi : LFunctor B (EnvCat unitCat),
      Nonempty (SNatIso (SFunctor.postcomp Phi b) (isbellEmbed unitCat)) ->
      ¬ IsEquivFunctor Phi) := by
  -- Obtain ext : B -> Set extending emptyFun : 1 -> Set
  rcases (hB.2 setCat setCat_isBicomplete emptyFun).1 with ⟨ext, hExtLim, hExtColim, ⟨hExtIso⟩⟩
  have hExtTerm : PreservesTerminal ext := preservesTerminal_of_limits hExtLim
  have hExtCop : PreservesBinCoprod ext := preservesBinCoprod_of_colimits hExtColim
  have hNoFact : ¬ ∃ Psi : LFunctor (EnvCat unitCat) B,
      PreservesTerminal Psi ∧ PreservesBinCoprod Psi ∧
      Nonempty (SNatIso (SFunctor.postcomp Psi (isbellEmbed unitCat)) b) := by
    rintro ⟨Psi, hPsiT, hPsiC, ⟨hPsiIso⟩⟩
    apply no_functor_env1_to_set
    refine ⟨LFunctor.comp ext Psi, ?_, ?_, ?_⟩
    · intro T hT; exact hExtTerm (Psi.obj T) (hPsiT T hT)
    · intro A1 A2 S inl inr hS
      exact hExtCop _ _ _ _ _ (hPsiC A1 A2 S inl inr hS)
    · let iso1 : Iso (Psi.obj ((isbellEmbed unitCat).obj ())) (b.obj ()) := {
        hom := hPsiIso.hom ()
        inv := hPsiIso.inv ()
        hom_inv := hPsiIso.hom_inv ()
        inv_hom := hPsiIso.inv_hom ()
      }
      let iso2 : Iso (ext.obj (b.obj ())) Empty := {
        hom := hExtIso.hom ()
        inv := hExtIso.inv ()
        hom_inv := hExtIso.hom_inv ()
        inv_hom := hExtIso.inv_hom ()
      }
      exact ⟨isoTrans (mapIso ext iso1) iso2⟩
  refine ⟨hNoFact, ?_⟩
  intro Phi ⟨hPhiIso⟩ ⟨Psi, ⟨eta⟩, ⟨eps⟩⟩
  apply hNoFact
  refine ⟨Psi, preservesTerminal_of_equiv eta eps, preservesBinCoprod_of_equiv eta eps, ?_⟩
  -- Build SNatIso (Psi o i) b from Phi o b ~= i and Psi o Phi ~= id
  refine ⟨{
    hom := fun u => B.comp (eta.hom (b.obj u)) (Psi.map (hPhiIso.inv u))
    inv := fun u => B.comp (Psi.map (hPhiIso.hom u)) (eta.inv (b.obj u))
    hom_inv := fun u => by
      rw [B.comp_assoc, ← B.comp_assoc (eta.inv (b.obj u)), eta.hom_inv (b.obj u),
          B.id_comp, ← Psi.map_comp, hPhiIso.inv_hom u, Psi.map_id]
    inv_hom := fun u => by
      rw [B.comp_assoc, ← B.comp_assoc (Psi.map (hPhiIso.inv u)), ← Psi.map_comp,
          hPhiIso.hom_inv u, Psi.map_id, B.id_comp, eta.inv_hom (b.obj u)]
    naturality := fun {u1 u2} f => by
      cases u1; cases u2; cases f
      dsimp only [SFunctor.postcomp]
      rw [(isbellEmbed unitCat).map_id, Psi.map_id, B.comp_id, b.map_id, B.id_comp]
  }⟩

theorem main_proof : type_of% @OMA.S_mo_374958.main := by
  refine ⟨part1_proof, ?_, part3_proof, ?_⟩
  · intro C
    exact ⟨env_isBicomplete C, env_orthFactSys C⟩
  · refine ⟨setCat_isBicomplete, ?_, no_functor_env1_to_set, part4d_proof⟩
    exact ⟨env1Terminal, env1Initial, env1Sum, env1Sum, env1Prod, env1Prod,
      env1Sum_inl1, env1Sum_inr1, env1Sum_inl2, env1Sum_inr2,
      env1Prod_fst1, env1Prod_snd1, env1Prod_fst2, env1Prod_snd2,
      env1Terminal_isTerminal, env1Initial_isInitial,
      env1Sum_isBinCoprod1, env1Sum_isBinCoprod2, ⟨@isoRefl (EnvCat unitCat) env1Sum⟩,
      env1Prod_isBinProd1, env1Prod_isBinProd2, ⟨@isoRefl (EnvCat unitCat) env1Prod⟩⟩

end OMA.P_mo_374958

theorem OMA.solution : type_of% @OMA.S_mo_374958.main :=
  OMA.P_mo_374958.main_proof
