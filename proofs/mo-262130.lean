import OMAStatements.S_mo_262130

open OMA.S_mo_262130

private theorem iso_ext {E : CCC} {a b : E.Obj} {α β : Iso E a b}
    (h1 : α.hom = β.hom) (h2 : α.inv = β.inv) : α = β := by
  cases α with
  | mk ah ai _ _ =>
    cases β with
    | mk bh bi _ _ =>
      dsimp at h1 h2
      subst h1
      subst h2
      rfl

private theorem liftIso_id (E : CCC) {X : Type} (f : X → E.Obj) (t : CCCType X) :
    liftIso E (fun x => Iso.id E (f x)) t = Iso.id E (evalCCC E f t) := by
  induction t with
  | var x => rfl
  | one => rfl
  | prod t₁ t₂ ih₁ ih₂ =>
    apply iso_ext
    · dsimp only [liftIso]
      rw [ih₁, ih₂]
      dsimp only [Iso.id, evalCCC]
      exact E.prodMap_id (evalCCC E f t₁) (evalCCC E f t₂)
    · dsimp only [liftIso]
      rw [ih₁, ih₂]
      dsimp only [Iso.id, evalCCC]
      exact E.prodMap_id (evalCCC E f t₁) (evalCCC E f t₂)
  | exp t₁ t₂ ih₁ ih₂ =>
    apply iso_ext
    · dsimp only [liftIso]
      rw [ih₁, ih₂]
      dsimp only [Iso.id, evalCCC]
      exact E.expMap_id (evalCCC E f t₁) (evalCCC E f t₂)
    · dsimp only [liftIso]
      rw [ih₁, ih₂]
      dsimp only [Iso.id, evalCCC]
      exact E.expMap_id (evalCCC E f t₁) (evalCCC E f t₂)

private theorem liftIso_comp (E : CCC) {X : Type} {f g h : X → E.Obj}
    (α : ∀ x, Iso E (f x) (g x)) (β : ∀ x, Iso E (g x) (h x)) (t : CCCType X) :
    liftIso E (fun x => Iso.comp (α x) (β x)) t =
      Iso.comp (liftIso E α t) (liftIso E β t) := by
  induction t with
  | var x => rfl
  | one =>
    apply iso_ext
    · dsimp [liftIso, Iso.comp, Iso.id]
      exact (E.id_comp (E.id E.one)).symm
    · dsimp [liftIso, Iso.comp, Iso.id]
      exact (E.id_comp (E.id E.one)).symm
  | prod t₁ t₂ ih₁ ih₂ =>
    apply iso_ext
    · dsimp only [liftIso]
      rw [ih₁, ih₂]
      dsimp only [Iso.comp, evalCCC]
      exact E.prodMap_comp (liftIso E α t₁).hom (liftIso E β t₁).hom
        (liftIso E α t₂).hom (liftIso E β t₂).hom
    · dsimp only [liftIso]
      rw [ih₁, ih₂]
      dsimp only [Iso.comp, evalCCC]
      exact E.prodMap_comp (liftIso E β t₁).inv (liftIso E α t₁).inv
        (liftIso E β t₂).inv (liftIso E α t₂).inv
  | exp t₁ t₂ ih₁ ih₂ =>
    apply iso_ext
    · dsimp only [liftIso]
      rw [ih₁, ih₂]
      dsimp only [Iso.comp, evalCCC]
      exact E.expMap_comp (liftIso E α t₁).inv (liftIso E β t₁).inv
        (liftIso E α t₂).hom (liftIso E β t₂).hom
    · dsimp only [liftIso]
      rw [ih₁, ih₂]
      dsimp only [Iso.comp, evalCCC]
      exact E.expMap_comp (liftIso E β t₁).hom (liftIso E α t₁).hom
        (liftIso E β t₂).inv (liftIso E α t₂).inv

private theorem liftIso_symm (E : CCC) {X : Type} {f g : X → E.Obj}
    (α : ∀ x, Iso E (f x) (g x)) (t : CCCType X) :
    liftIso E (fun x => Iso.symm (α x)) t = Iso.symm (liftIso E α t) := by
  induction t with
  | var x => rfl
  | one => rfl
  | prod t₁ t₂ ih₁ ih₂ =>
    apply iso_ext
    · dsimp only [liftIso]
      rw [ih₁, ih₂]
      rfl
    · dsimp only [liftIso]
      rw [ih₁, ih₂]
      rfl
  | exp t₁ t₂ ih₁ ih₂ =>
    apply iso_ext
    · dsimp only [liftIso]
      rw [ih₁, ih₂]
      rfl
    · dsimp only [liftIso]
      rw [ih₁, ih₂]
      rfl

private theorem liftPosHom_id (E : CCC) {X : Type} (f : X → E.Obj) (t : PosCCCType X) :
    liftPosHom E (fun x => E.id (f x)) t = E.id (evalPos E f t) := by
  induction t with
  | var x => rfl
  | one => rfl
  | prod t₁ t₂ ih₁ ih₂ =>
    dsimp [liftPosHom, evalPos]
    rw [ih₁, ih₂]
    exact E.prodMap_id (evalPos E f t₁) (evalPos E f t₂)

private theorem liftPosHom_comp (E : CCC) {X : Type} {f g h : X → E.Obj}
    (α : ∀ x, E.Hom (f x) (g x)) (β : ∀ x, E.Hom (g x) (h x)) (t : PosCCCType X) :
    liftPosHom E (fun x => E.comp (α x) (β x)) t =
      E.comp (liftPosHom E α t) (liftPosHom E β t) := by
  induction t with
  | var x => rfl
  | one =>
    dsimp [liftPosHom, evalPos]
    exact (E.id_comp (E.id E.one)).symm
  | prod t₁ t₂ ih₁ ih₂ =>
    dsimp [liftPosHom, evalPos]
    rw [ih₁, ih₂]
    exact E.prodMap_comp (liftPosHom E α t₁) (liftPosHom E β t₁)
      (liftPosHom E α t₂) (liftPosHom E β t₂)

private theorem obstruction_not_full2Lift (E : CCC) (a b c : E.Obj)
    (u : E.Hom a b) (hno : E.Hom (E.exp a c) (E.exp b c) → False) :
    ¬ HasFull2Lift E := by
  intro hfull
  let f : Bool → E.Obj := fun x => match x with | false => a | true => c
  let g : Bool → E.Obj := fun x => match x with | false => b | true => c
  let α : ∀ x : Bool, E.Hom (f x) (g x) := fun x =>
    match x with
    | false => u
    | true => E.id c
  rcases hfull Bool f g α with ⟨L, _⟩
  exact hno (L (CCCType.exp (CCCType.var false) (CCCType.var true)))

private theorem boolCCC_no_true_false (h : BoolCCC.Hom true false) : False := by
  rcases h.down with h1 | h1 <;> exact Bool.noConfusion h1

theorem OMA.solution : type_of% @OMA.S_mo_262130.main :=
  ⟨fun E _ f t => liftIso_id E f t,
   fun E _ _ _ _ α β t => liftIso_comp E α β t,
   fun E _ _ _ α t => liftIso_symm E α t,
   fun E _ f t => liftPosHom_id E f t,
   fun E _ _ _ _ α β t => liftPosHom_comp E α β t,
   fun E a b c u hno => obstruction_not_full2Lift E a b c u hno,
   ⟨boolCCC_no_true_false, fun t => ⟨liftPosHom BoolCCC (fun _ => boolArrow) t⟩⟩,
   ⟨boolCCC_no_true_false,
    obstruction_not_full2Lift BoolCCC false true false boolArrow boolCCC_no_true_false⟩⟩
