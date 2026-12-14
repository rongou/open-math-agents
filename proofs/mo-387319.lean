import OMAStatements.S_mo_387319

open OMA.S_mo_387319

private theorem natTrans_ext {C : SmallCat} {P Q : Presheaf C}
    {α β : NatTrans P Q} (h : ∀ c x, α.app c x = β.app c x) : α = β := by
  cases α with
  | mk app₁ nat₁ =>
    cases β with
    | mk app₂ nat₂ =>
      have happ : app₁ = app₂ := by
        funext c x
        exact h c x
      subst happ
      rfl

private def yonedaEquiv (C : SmallCat) (c : C.Obj) (P : Presheaf C) :
    NatTrans (yoneda C c) P ≃ P.obj c where
  toFun α := α.app c (C.id c)
  invFun x :=
    { app := fun _ f => P.map f x
      natural := fun g f => P.map_comp g f x }
  left_inv α := by
    apply natTrans_ext
    intro a f
    dsimp
    rw [← α.natural f (C.id c)]
    exact congrArg (α.app a) (C.comp_id f)
  right_inv x := P.map_id x

private def nerveIsoRes {D C : SmallCat} (F : Functor D C) (P : Presheaf C) :
    PshIso (nervePsh F P) (resPsh F P) where
  hom :=
    { app := fun d α => (yonedaEquiv C (F.mapObj d) P) α
      natural := fun {d₁ d₂} g α => by
        dsimp [nervePsh, resPsh, NatTrans.comp, yonedaHom, yonedaEquiv]
        rw [C.id_comp]
        have h := α.natural (F.mapHom g) (C.id (F.mapObj d₂))
        dsimp [yoneda] at h
        rw [C.comp_id] at h
        exact h }
  inv :=
    { app := fun d x => (yonedaEquiv C (F.mapObj d) P).symm x
      natural := fun {d₁ d₂} g x => by
        apply natTrans_ext
        intro a h
        dsimp [nervePsh, resPsh, NatTrans.comp, yonedaHom, yonedaEquiv]
        exact (P.map_comp h (F.mapHom g) x).symm }
  hom_inv := by
    apply natTrans_ext
    intro d α
    exact (yonedaEquiv C (F.mapObj d) P).left_inv α
  inv_hom := by
    apply natTrans_ext
    intro d x
    exact (yonedaEquiv C (F.mapObj d) P).right_inv x

private def lanAdjRes {D C : SmallCat} (F : Functor D C) :
    PshAdjunction (lanPsh F) (lanPshMap F) (resPsh F) (resPshMap F) where
  homEquiv Q P :=
    { toFun := fun φ => NatTrans.comp (lanUnit F Q) (resPshMap F φ)
      invFun := fun ψ =>
        { app := fun c =>
            Quot.lift (fun r : LanRaw F Q c => P.map r.2.2 (ψ.app r.1 r.2.1))
              (by
                intro x y hrel
                cases hrel with
                | slide g q h =>
                  dsimp
                  rw [ψ.natural g q]
                  exact (P.map_comp h (F.mapHom g) (ψ.app _ q)).symm)
          natural := fun {a b} f x => by
            induction x using Quot.ind with
            | _ r =>
              rcases r with ⟨d, q, h⟩
              exact P.map_comp f h (ψ.app d q) }
      left_inv := fun φ => by
        apply natTrans_ext
        intro c x
        induction x using Quot.ind with
        | _ r =>
          rcases r with ⟨d, q, h⟩
          let y : (lanPsh F Q).obj (F.mapObj d) :=
            Quot.mk (LanRel F Q (F.mapObj d)) ⟨d, q, C.id (F.mapObj d)⟩
          exact (φ.natural h y).symm.trans
            (congrArg (φ.app c) (congrArg (Quot.mk (LanRel F Q c)) (by dsimp; rw [C.comp_id])))
      right_inv := fun ψ => by
        apply natTrans_ext
        intro d q
        exact P.map_id (ψ.app d q) }
  natural_left α φ := by
    apply natTrans_ext
    intro d q
    rfl
  natural_right φ β := by
    apply natTrans_ext
    intro d q
    rfl

private def lanAdjNerve {D C : SmallCat} (F : Functor D C) :
    PshAdjunction (lanPsh F) (lanPshMap F) (nervePsh F) (nervePshMap F) where
  homEquiv Q P :=
    { toFun := fun φ => NatTrans.comp ((lanAdjRes F).homEquiv Q P φ) (nerveIsoRes F P).inv
      invFun := fun ψ =>
        ((lanAdjRes F).homEquiv Q P).symm (NatTrans.comp ψ (nerveIsoRes F P).hom)
      left_inv := fun φ => by
        have hcomp :
            NatTrans.comp (NatTrans.comp ((lanAdjRes F).homEquiv Q P φ) (nerveIsoRes F P).inv)
              (nerveIsoRes F P).hom =
            (lanAdjRes F).homEquiv Q P φ := by
          apply natTrans_ext
          intro d q
          exact (yonedaEquiv C (F.mapObj d) P).right_inv _
        dsimp
        rw [hcomp]
        exact ((lanAdjRes F).homEquiv Q P).left_inv φ
      right_inv := fun ψ => by
        dsimp
        rw [((lanAdjRes F).homEquiv Q P).apply_symm_apply]
        apply natTrans_ext
        intro d q
        exact (yonedaEquiv C (F.mapObj d) P).left_inv (ψ.app d q) }
  natural_left α φ := by
    apply natTrans_ext
    intro d q
    rfl
  natural_right φ β := by
    apply natTrans_ext
    intro d q
    apply natTrans_ext
    intro a h
    dsimp [NatTrans.comp, nervePshMap, nerveIsoRes, yonedaEquiv, lanAdjRes, lanUnit, resPshMap]
    exact (β.natural h _).symm

private def resAdjRan {D C : SmallCat} (F : Functor D C) :
    PshAdjunction (resPsh F) (resPshMap F) (ranPsh F) (ranPshMap F) where
  homEquiv P Q :=
    { toFun := fun φ =>
        { app := fun c x =>
            { app := fun d h => φ.app d (P.map h x)
              natural := fun {d₁ d₂} g h => by
                change φ.app d₁ (P.map (C.comp (F.mapHom g) h) x) = Q.map g (φ.app d₂ (P.map h x))
                rw [P.map_comp (F.mapHom g) h x]
                exact φ.natural g (P.map h x) }
          natural := fun {a b} f x => by
            apply natTrans_ext
            intro d h
            dsimp [ranPsh, NatTrans.comp, resPshMap, yonedaHom]
            exact congrArg (φ.app d) (P.map_comp h f x).symm }
      invFun := fun ψ =>
        { app := fun d x => (ψ.app (F.mapObj d) x).app d (C.id (F.mapObj d))
          natural := fun {d₁ d₂} g x => by
            dsimp [resPsh]
            rw [ψ.natural (F.mapHom g) x]
            dsimp [ranPsh, NatTrans.comp, resPshMap, yonedaHom]
            rw [C.id_comp, ← C.comp_id (F.mapHom g)]
            exact (ψ.app (F.mapObj d₂) x).natural g (C.id (F.mapObj d₂)) }
      left_inv := fun φ => by
        apply natTrans_ext
        intro d x
        exact congrArg (φ.app d) (P.map_id x)
      right_inv := fun ψ => by
        apply natTrans_ext
        intro c x
        apply natTrans_ext
        intro d h
        dsimp
        rw [ψ.natural h x]
        dsimp [ranPsh, NatTrans.comp, resPshMap, yonedaHom]
        exact congrArg ((ψ.app c x).app d) (C.id_comp h) }
  natural_left α φ := by
    apply natTrans_ext
    intro c x
    apply natTrans_ext
    intro d h
    dsimp [NatTrans.comp, resPshMap]
    exact congrArg (φ.app d) (α.natural h x)
  natural_right φ β := by
    apply natTrans_ext
    intro c x
    apply natTrans_ext
    intro d h
    rfl

private def lanYonedaIso {D C : SmallCat} (F : Functor D C) (d : D.Obj) :
    PshIso (lanPsh F (yoneda D d)) (yoneda C (F.mapObj d)) where
  hom :=
    { app := fun c =>
        Quot.lift (fun r : LanRaw F (yoneda D d) c => C.comp r.2.2 (F.mapHom r.2.1))
          (by
            intro x y hrel
            cases hrel with
            | slide g q h =>
              let q' : D.Hom _ d := q
              change C.comp h (F.mapHom (D.comp g q')) = C.comp (C.comp h (F.mapHom g)) (F.mapHom q')
              rw [F.map_comp g q', ← C.comp_assoc])
      natural := fun {a b} f x => by
        induction x using Quot.ind with
        | _ r =>
          rcases r with ⟨d', q, h⟩
          exact C.comp_assoc f h (F.mapHom q) }
  inv :=
    { app := fun c h => Quot.mk (LanRel F (yoneda D d) c) ⟨d, D.id d, h⟩
      natural := fun _ _ => rfl }
  hom_inv := by
    apply natTrans_ext
    intro c x
    induction x using Quot.ind with
    | _ r =>
      rcases r with ⟨d', q, h⟩
      let q' : D.Hom d' d := q
      have hslide := Quot.sound (LanRel.slide (F := F) (Q := yoneda D d) (c := c) q' (D.id d) h)
      have hq : (yoneda D d).map q' (D.id d) = q' := D.comp_id q'
      rw [hq] at hslide
      exact hslide.symm
  inv_hom := by
    apply natTrans_ext
    intro c h
    let h' : C.Hom c (F.mapObj d) := h
    change C.comp h' (F.mapHom (D.id d)) = h'
    rw [F.map_id, C.comp_id]

private def coprodInl {C : SmallCat} (Q₁ Q₂ : Presheaf C) :
    NatTrans Q₁ (coprodPsh Q₁ Q₂) where
  app _ q := Sum.inl q
  natural _ _ := rfl

private def coprodInr {C : SmallCat} (Q₁ Q₂ : Presheaf C) :
    NatTrans Q₂ (coprodPsh Q₁ Q₂) where
  app _ q := Sum.inr q
  natural _ _ := rfl

private def lanCoprodIso {D C : SmallCat} (F : Functor D C) (Q₁ Q₂ : Presheaf D) :
    PshIso (lanPsh F (coprodPsh Q₁ Q₂)) (coprodPsh (lanPsh F Q₁) (lanPsh F Q₂)) where
  hom :=
    { app := fun c =>
        Quot.lift
          (fun r : LanRaw F (coprodPsh Q₁ Q₂) c =>
            match r.2.1 with
            | Sum.inl q₁ => Sum.inl (Quot.mk (LanRel F Q₁ c) ⟨r.1, q₁, r.2.2⟩)
            | Sum.inr q₂ => Sum.inr (Quot.mk (LanRel F Q₂ c) ⟨r.1, q₂, r.2.2⟩))
          (by
            intro x y hrel
            cases hrel with
            | slide g q h =>
              cases q with
              | inl q₁ =>
                exact congrArg Sum.inl (Quot.sound (LanRel.slide g q₁ h))
              | inr q₂ =>
                exact congrArg Sum.inr (Quot.sound (LanRel.slide g q₂ h)))
      natural := fun {a b} f x => by
        induction x using Quot.ind with
        | _ r =>
          rcases r with ⟨d, q, h⟩
          cases q <;> rfl }
  inv :=
    { app := fun c x =>
        match x with
        | Sum.inl y => (lanPshMap F (coprodInl Q₁ Q₂)).app c y
        | Sum.inr y => (lanPshMap F (coprodInr Q₁ Q₂)).app c y
      natural := fun {a b} f x => by
        cases x with
        | inl y => exact (lanPshMap F (coprodInl Q₁ Q₂)).natural f y
        | inr y => exact (lanPshMap F (coprodInr Q₁ Q₂)).natural f y }
  hom_inv := by
    apply natTrans_ext
    intro c x
    induction x using Quot.ind with
    | _ r =>
      rcases r with ⟨d, q, h⟩
      cases q <;> rfl
  inv_hom := by
    apply natTrans_ext
    intro c x
    cases x with
    | inl y =>
      induction y using Quot.ind with
      | _ r => rfl
    | inr y =>
      induction y using Quot.ind with
      | _ r => rfl

private theorem fullFaithful_comp {D C : SmallCat} {F : Functor D C} (ff : FullFaithful F)
    {d₁ d₂ d₃ : D.Obj} (h : C.Hom (F.mapObj d₁) (F.mapObj d₂)) (g : D.Hom d₂ d₃) :
    D.comp ((ff.homEquiv d₁ d₂).symm h) g = (ff.homEquiv d₁ d₃).symm (C.comp h (F.mapHom g)) := by
  apply (ff.homEquiv d₁ d₃).injective
  rw [(ff.homEquiv d₁ d₃).apply_symm_apply, ff.toFun_eq, F.map_comp, ← ff.toFun_eq,
      (ff.homEquiv d₁ d₂).apply_symm_apply]

private theorem fullFaithful_comp_left {D C : SmallCat} {F : Functor D C} (ff : FullFaithful F)
    {d₁ d₂ d₃ : D.Obj} (g : D.Hom d₁ d₂) (h : C.Hom (F.mapObj d₂) (F.mapObj d₃)) :
    D.comp g ((ff.homEquiv d₂ d₃).symm h) = (ff.homEquiv d₁ d₃).symm (C.comp (F.mapHom g) h) := by
  apply (ff.homEquiv d₁ d₃).injective
  rw [(ff.homEquiv d₁ d₃).apply_symm_apply, ff.toFun_eq, F.map_comp,
      ← ff.toFun_eq ((ff.homEquiv d₂ d₃).symm h), (ff.homEquiv d₂ d₃).apply_symm_apply]

private theorem fullFaithful_id {D C : SmallCat} {F : Functor D C} (ff : FullFaithful F)
    (d : D.Obj) : (ff.homEquiv d d).symm (C.id (F.mapObj d)) = D.id d := by
  apply (ff.homEquiv d d).injective
  rw [(ff.homEquiv d d).apply_symm_apply, ff.toFun_eq, F.map_id]

private theorem lanUnit_isPshIso_of_fullFaithful {D C : SmallCat} (F : Functor D C)
    (ff : FullFaithful F) (Q : Presheaf D) : IsPshIso (lanUnit F Q) := by
  let β : NatTrans (resPsh F (lanPsh F Q)) Q :=
    { app := fun d' =>
        Quot.lift (fun r : LanRaw F Q (F.mapObj d') => Q.map ((ff.homEquiv d' r.1).symm r.2.2) r.2.1)
          (by
            intro x y hrel
            cases hrel with
            | slide g q h =>
              dsimp
              rw [← Q.map_comp, fullFaithful_comp ff h g])
      natural := fun {d₁ d₂} g x => by
        induction x using Quot.ind with
        | _ r =>
          rcases r with ⟨d, q, h⟩
          dsimp [resPsh, lanPsh]
          rw [← fullFaithful_comp_left ff g h, Q.map_comp] }
  refine ⟨β, ?_, ?_⟩
  · apply natTrans_ext
    intro d q
    dsimp [NatTrans.comp, lanUnit, β]
    rw [fullFaithful_id ff d, Q.map_id]
    rfl
  · apply natTrans_ext
    intro d' x
    induction x using Quot.ind with
    | _ r =>
      rcases r with ⟨d, q, h⟩
      dsimp [NatTrans.comp, lanUnit, β]
      have hslide :=
        Quot.sound (LanRel.slide (F := F) (Q := Q) (c := F.mapObj d')
          ((ff.homEquiv d' d).symm h) q (C.id (F.mapObj d')))
      rw [C.id_comp, ← ff.toFun_eq, (ff.homEquiv d' d).apply_symm_apply] at hslide
      exact hslide

private theorem collapse_no_rightAdjoint : ¬ HasRightAdjoint collapseFunctor := by
  rintro ⟨⟨G, adj⟩⟩
  have h1 : true = G.mapObj () := ((adj.homEquiv true ()) ()).down
  have h2 : false = G.mapObj () := ((adj.homEquiv false ()) ()).down
  exact Bool.noConfusion (h1.trans h2.symm)

private theorem incl_no_rightAdjoint : ¬ HasRightAdjoint inclFunctor := by
  rintro ⟨⟨G, adj⟩⟩
  have h : true = false := ((adj.homEquiv () false).symm ()).down
  exact Bool.noConfusion h

private def incl_fullFaithful : FullFaithful inclFunctor where
  homEquiv _ _ :=
    { toFun := fun _ => ⟨rfl⟩
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun x => by cases x; rfl }
  toFun_eq _ := rfl

private theorem collapse_unit_not_iso :
    ¬ IsPshIso (lanUnit collapseFunctor (yoneda Discrete2Cat true)) := by
  rintro ⟨β, _, _⟩
  let x : (resPsh collapseFunctor (lanPsh collapseFunctor (yoneda Discrete2Cat true))).obj false :=
    Quot.mk (LanRel collapseFunctor (yoneda Discrete2Cat true) ()) ⟨true, ⟨rfl⟩, ()⟩
  have h : false = true := (β.app false x).down
  exact Bool.noConfusion h

theorem OMA.solution : type_of% @OMA.S_mo_387319.main :=
  ⟨fun C c P => ⟨yonedaEquiv C c P⟩,
   fun _ _ F P => ⟨nerveIsoRes F P⟩,
   fun _ _ F => ⟨⟨lanAdjRes F⟩, ⟨lanAdjNerve F⟩, ⟨resAdjRan F⟩⟩,
   fun _ _ F d => ⟨lanYonedaIso F d⟩,
   fun _ _ F Q₁ Q₂ => ⟨lanCoprodIso F Q₁ Q₂⟩,
   fun _ _ F ff Q => lanUnit_isPshIso_of_fullFaithful F ff Q,
   ⟨collapse_no_rightAdjoint, incl_no_rightAdjoint, ⟨incl_fullFaithful⟩⟩,
   collapse_unit_not_iso⟩
