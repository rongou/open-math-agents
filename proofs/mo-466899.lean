import OMAStatements.S_mo_466899

namespace OMA.P_mo_466899

open OMA.S_mo_466899

-- Basic additive group & bilinear lemmas for PreAddCat

private lemma pa_add_zero (A : PreAddCat) {X Y : A.Obj} (f : A.Hom X Y) :
    A.add f (A.zero X Y) = f := by
  rw [A.add_comm, A.zero_add]

private lemma pa_neg_add (A : PreAddCat) {X Y : A.Obj} (f : A.Hom X Y) :
    A.add (A.neg f) f = A.zero X Y := by
  rw [A.add_comm, A.add_neg]

private lemma pa_add_left_cancel (A : PreAddCat) {X Y : A.Obj} {f g h : A.Hom X Y}
    (heq : A.add f g = A.add f h) : g = h := by
  have h1 := congrArg (A.add (A.neg f)) heq
  rw [← A.add_assoc, ← A.add_assoc, pa_neg_add, A.zero_add, A.zero_add] at h1
  exact h1

private lemma pa_neg_zero (A : PreAddCat) (X Y : A.Obj) :
    A.neg (A.zero X Y) = A.zero X Y := by
  apply pa_add_left_cancel A (f := A.zero X Y)
  rw [A.add_neg, A.zero_add]

private lemma pa_neg_neg (A : PreAddCat) {X Y : A.Obj} (f : A.Hom X Y) :
    A.neg (A.neg f) = f := by
  apply pa_add_left_cancel A (f := A.neg f)
  rw [A.add_neg, pa_neg_add]

private lemma pa_neg_add_distrib (A : PreAddCat) {X Y : A.Obj} (f g : A.Hom X Y) :
    A.neg (A.add f g) = A.add (A.neg f) (A.neg g) := by
  apply pa_add_left_cancel A (f := A.add f g)
  rw [A.add_neg]
  rw [A.add_assoc, ← A.add_assoc g (A.neg f) (A.neg g), A.add_comm g (A.neg f),
      A.add_assoc (A.neg f) g (A.neg g), A.add_neg, pa_add_zero, A.add_neg]

private lemma pa_sub_eq_zero (A : PreAddCat) {X Y : A.Obj} {f g : A.Hom X Y}
    (h : A.add f (A.neg g) = A.zero X Y) : f = g := by
  have h1 := congrArg (fun k => A.add k g) h
  rw [A.add_assoc, pa_neg_add, pa_add_zero, A.zero_add] at h1
  exact h1

private lemma pa_comp_neg (A : PreAddCat) {X Y Z : A.Obj} (g : A.Hom Y Z) (f : A.Hom X Y) :
    A.comp g (A.neg f) = A.neg (A.comp g f) := by
  apply pa_add_left_cancel A (f := A.comp g f)
  rw [← A.comp_add, A.add_neg, A.comp_zero, A.add_neg]

private lemma pa_neg_comp (A : PreAddCat) {X Y Z : A.Obj} (g : A.Hom Y Z) (f : A.Hom X Y) :
    A.comp (A.neg g) f = A.neg (A.comp g f) := by
  apply pa_add_left_cancel A (f := A.comp g f)
  rw [← A.add_comp, A.add_neg, A.zero_comp, A.add_neg]

private lemma functor_map_neg {A B : PreAddCat} (F : AddFunctor A B) {X Y : A.Obj}
    (f : A.Hom X Y) : F.map (A.neg f) = B.neg (F.map f) := by
  apply pa_add_left_cancel B (f := F.map f)
  rw [← F.map_add, A.add_neg, F.map_zero, B.add_neg]

-- Part 1: Stable quotient category stmod(A) = A / P

private lemma factorIdeal_comp_left (A : PreAddCat) (P : A.Obj → Prop)
    {X Y Z : A.Obj} (k : A.Hom Y Z) {f : A.Hom X Y} (hf : FactorIdeal A P f) :
    FactorIdeal A P (A.comp k f) := by
  induction hf with
  | zero =>
    rw [A.comp_zero]
    exact FactorIdeal.zero _ _
  | factor hp g h =>
    rw [← A.comp_assoc]
    exact FactorIdeal.factor hp (A.comp k g) h
  | add _ _ ih1 ih2 =>
    rw [A.comp_add]
    exact FactorIdeal.add ih1 ih2
  | neg _ ih =>
    rw [pa_comp_neg]
    exact FactorIdeal.neg ih

private lemma factorIdeal_comp_right (A : PreAddCat) (P : A.Obj → Prop)
    {X Y Z : A.Obj} {f : A.Hom Y Z} (hf : FactorIdeal A P f) (k : A.Hom X Y) :
    FactorIdeal A P (A.comp f k) := by
  induction hf with
  | zero =>
    rw [A.zero_comp]
    exact FactorIdeal.zero _ _
  | factor hp g h =>
    rw [A.comp_assoc]
    exact FactorIdeal.factor hp g (A.comp h k)
  | add _ _ ih1 ih2 =>
    rw [A.add_comp]
    exact FactorIdeal.add ih1 ih2
  | neg _ ih =>
    rw [pa_neg_comp]
    exact FactorIdeal.neg ih

private lemma stableRel_refl (A : PreAddCat) (P : A.Obj → Prop) {X Y : A.Obj}
    (f : A.Hom X Y) : StableRel A P f f := by
  unfold StableRel
  rw [A.add_neg]
  exact FactorIdeal.zero X Y

private lemma stableRel_symm (A : PreAddCat) (P : A.Obj → Prop) {X Y : A.Obj}
    {f g : A.Hom X Y} (h : StableRel A P f g) : StableRel A P g f := by
  unfold StableRel at h ⊢
  have heq : A.add g (A.neg f) = A.neg (A.add f (A.neg g)) := by
    rw [pa_neg_add_distrib, pa_neg_neg, A.add_comm]
  rw [heq]
  exact FactorIdeal.neg h

private lemma stableRel_trans (A : PreAddCat) (P : A.Obj → Prop) {X Y : A.Obj}
    {f g h : A.Hom X Y} (h1 : StableRel A P f g) (h2 : StableRel A P g h) :
    StableRel A P f h := by
  unfold StableRel at h1 h2 ⊢
  have heq : A.add f (A.neg h) = A.add (A.add f (A.neg g)) (A.add g (A.neg h)) := by
    rw [A.add_assoc, ← A.add_assoc (A.neg g) g (A.neg h), pa_neg_add, A.zero_add]
  rw [heq]
  exact FactorIdeal.add h1 h2

private def stableSetoid (A : PreAddCat) (P : A.Obj → Prop) (X Y : A.Obj) :
    Setoid (A.Hom X Y) where
  r := StableRel A P
  iseqv := ⟨stableRel_refl A P, stableRel_symm A P, stableRel_trans A P⟩

private lemma stableRel_comp (A : PreAddCat) (P : A.Obj → Prop) {X Y Z : A.Obj}
    {g₁ g₂ : A.Hom Y Z} {f₁ f₂ : A.Hom X Y}
    (hg : StableRel A P g₁ g₂) (hf : StableRel A P f₁ f₂) :
    StableRel A P (A.comp g₁ f₁) (A.comp g₂ f₂) := by
  unfold StableRel at hg hf ⊢
  have heq : A.add (A.comp g₁ f₁) (A.neg (A.comp g₂ f₂)) =
      A.add (A.comp (A.add g₁ (A.neg g₂)) f₁) (A.comp g₂ (A.add f₁ (A.neg f₂))) := by
    rw [A.add_comp, pa_neg_comp, A.comp_add, pa_comp_neg]
    rw [A.add_assoc, ← A.add_assoc (A.neg (A.comp g₂ f₁)) (A.comp g₂ f₁), pa_neg_add, A.zero_add]
  rw [heq]
  exact FactorIdeal.add (factorIdeal_comp_right A P hg f₁) (factorIdeal_comp_left A P g₂ hf)

private lemma stableRel_add (A : PreAddCat) (P : A.Obj → Prop) {X Y : A.Obj}
    {f₁ f₂ g₁ g₂ : A.Hom X Y}
    (hf : StableRel A P f₁ f₂) (hg : StableRel A P g₁ g₂) :
    StableRel A P (A.add f₁ g₁) (A.add f₂ g₂) := by
  unfold StableRel at hf hg ⊢
  have heq : A.add (A.add f₁ g₁) (A.neg (A.add f₂ g₂)) =
      A.add (A.add f₁ (A.neg f₂)) (A.add g₁ (A.neg g₂)) := by
    rw [pa_neg_add_distrib, A.add_assoc, A.add_assoc, ← A.add_assoc g₁ (A.neg f₂),
        A.add_comm g₁ (A.neg f₂), A.add_assoc (A.neg f₂) g₁]
  rw [heq]
  exact FactorIdeal.add hf hg

private lemma stableRel_neg (A : PreAddCat) (P : A.Obj → Prop) {X Y : A.Obj}
    {f g : A.Hom X Y} (h : StableRel A P f g) :
    StableRel A P (A.neg f) (A.neg g) := by
  unfold StableRel at h ⊢
  have heq : A.add (A.neg f) (A.neg (A.neg g)) = A.neg (A.add f (A.neg g)) := by
    rw [pa_neg_add_distrib]
  rw [heq]
  exact FactorIdeal.neg h

private def stableCat (A : PreAddCat) (P : A.Obj → Prop) : PreAddCat where
  Obj := A.Obj
  Hom X Y := Quotient (stableSetoid A P X Y)
  id X := Quotient.mk (stableSetoid A P X X) (A.id X)
  comp {X Y Z} := Quotient.lift₂
    (fun g f => Quotient.mk (stableSetoid A P X Z) (A.comp g f))
    (fun _ _ _ _ hg hf => Quotient.sound (stableRel_comp A P hg hf))
  id_comp f := by
    induction f using Quotient.ind with
    | _ f' => exact congrArg (Quotient.mk _) (A.id_comp f')
  comp_id f := by
    induction f using Quotient.ind with
    | _ f' => exact congrArg (Quotient.mk _) (A.comp_id f')
  comp_assoc h g f := by
    induction h using Quotient.ind with
    | _ h' =>
      induction g using Quotient.ind with
      | _ g' =>
        induction f using Quotient.ind with
        | _ f' => exact congrArg (Quotient.mk _) (A.comp_assoc h' g' f')
  zero X Y := Quotient.mk (stableSetoid A P X Y) (A.zero X Y)
  add {X Y} := Quotient.lift₂
    (fun f g => Quotient.mk (stableSetoid A P X Y) (A.add f g))
    (fun _ _ _ _ hf hg => Quotient.sound (stableRel_add A P hf hg))
  neg {X Y} := Quotient.lift
    (fun f => Quotient.mk (stableSetoid A P X Y) (A.neg f))
    (fun _ _ h => Quotient.sound (stableRel_neg A P h))
  add_assoc f g h := by
    induction f using Quotient.ind with
    | _ f' =>
      induction g using Quotient.ind with
      | _ g' =>
        induction h using Quotient.ind with
        | _ h' => exact congrArg (Quotient.mk _) (A.add_assoc f' g' h')
  add_comm f g := by
    induction f using Quotient.ind with
    | _ f' =>
      induction g using Quotient.ind with
      | _ g' => exact congrArg (Quotient.mk _) (A.add_comm f' g')
  zero_add f := by
    induction f using Quotient.ind with
    | _ f' => exact congrArg (Quotient.mk _) (A.zero_add f')
  add_neg f := by
    induction f using Quotient.ind with
    | _ f' => exact congrArg (Quotient.mk _) (A.add_neg f')
  comp_zero f := by
    induction f using Quotient.ind with
    | _ f' => exact congrArg (Quotient.mk _) (A.comp_zero f')
  zero_comp f := by
    induction f using Quotient.ind with
    | _ f' => exact congrArg (Quotient.mk _) (A.zero_comp f')
  comp_add h f g := by
    induction h using Quotient.ind with
    | _ h' =>
      induction f using Quotient.ind with
      | _ f' =>
        induction g using Quotient.ind with
        | _ g' => exact congrArg (Quotient.mk _) (A.comp_add h' f' g')
  add_comp f g h := by
    induction f using Quotient.ind with
    | _ f' =>
      induction g using Quotient.ind with
      | _ g' =>
        induction h using Quotient.ind with
        | _ h' => exact congrArg (Quotient.mk _) (A.add_comp f' g' h')
  zeroObj := A.zeroObj
  zeroObj_hom_left X f := by
    induction f using Quotient.ind with
    | _ f' => exact congrArg (Quotient.mk _) (A.zeroObj_hom_left X f')
  zeroObj_hom_right X f := by
    induction f using Quotient.ind with
    | _ f' => exact congrArg (Quotient.mk _) (A.zeroObj_hom_right X f')

private def stableQuot (A : PreAddCat) (P : A.Obj → Prop) : AddFunctor A (stableCat A P) where
  obj X := X
  map f := Quotient.mk (stableSetoid A P _ _) f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_zero _ _ := rfl

private lemma functor_kills_ideal {A B : PreAddCat} {P : A.Obj → Prop}
    (F : AddFunctor A B) (hP : ∀ p, P p → F.map (A.id p) = B.zero (F.obj p) (F.obj p))
    {X Y : A.Obj} {f : A.Hom X Y} (hf : FactorIdeal A P f) :
    F.map f = B.zero (F.obj X) (F.obj Y) := by
  induction hf with
  | zero => exact F.map_zero _ _
  | factor hp g h =>
    have h1 : A.comp g h = A.comp g (A.comp (A.id _) h) := by rw [A.id_comp]
    rw [h1, F.map_comp, F.map_comp, hP _ hp, B.zero_comp, B.comp_zero]
  | add _ _ ih1 ih2 =>
    rw [F.map_add, ih1, ih2, B.zero_add]
  | neg _ ih =>
    rw [functor_map_neg, ih, pa_neg_zero]

private def mkStableQuotientData (A : PreAddCat) (P : A.Obj → Prop) :
    StableQuotientData A P where
  cat := stableCat A P
  quot := stableQuot A P
  quot_full {X Y} h := by
    induction h using Quotient.ind with
    | _ f => exact ⟨f, rfl⟩
  quot_ker f g := ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  kills_P p hp := by
    apply Quotient.sound
    show StableRel A P (A.id p) (A.zero p p)
    unfold StableRel
    rw [pa_neg_zero, pa_add_zero]
    have hid : A.id p = A.comp (A.id p) (A.id p) := (A.id_comp (A.id p)).symm
    rw [hid]
    exact FactorIdeal.factor hp (A.id p) (A.id p)
  univ B F hP := by
    have hresp : ∀ {X Y} (f g : A.Hom X Y), StableRel A P f g → F.map f = F.map g := by
      intro X Y f g hfg
      have h0 : F.map (A.add f (A.neg g)) = B.zero (F.obj X) (F.obj Y) :=
        functor_kills_ideal F hP hfg
      rw [F.map_add, functor_map_neg] at h0
      exact pa_sub_eq_zero B h0
    let G : AddFunctor (stableCat A P) B :=
      { obj := F.obj
        map := fun {X Y} => Quotient.lift F.map (fun f g h => hresp f g h)
        map_id := fun X => F.map_id X
        map_comp := fun g f => by
          induction g using Quotient.ind with
          | _ g' =>
            induction f using Quotient.ind with
            | _ f' => exact F.map_comp g' f'
        map_add := fun f g => by
          induction f using Quotient.ind with
          | _ f' =>
            induction g using Quotient.ind with
            | _ g' => exact F.map_add f' g'
        map_zero := fun X Y => F.map_zero X Y }
    exact ⟨G, fun _ => rfl, fun _ => HEq.rfl⟩

-- Part 2: Freyd envelope mod(T)

private lemma freydRel_refl (T : PreAddCat) (A B : FreydObj T) (α : FreydPreHom T A B) :
    FreydRel T A B α α :=
  ⟨T.zero A.tgt B.src, by rw [T.comp_zero, T.add_neg]⟩

private lemma freydRel_symm (T : PreAddCat) (A B : FreydObj T) {α β : FreydPreHom T A B}
    (h : FreydRel T A B α β) : FreydRel T A B β α := by
  rcases h with ⟨s, hs⟩
  refine ⟨T.neg s, ?_⟩
  rw [pa_comp_neg, hs, pa_neg_add_distrib, pa_neg_neg, T.add_comm]

private lemma freydRel_trans (T : PreAddCat) (A B : FreydObj T) {α β γ : FreydPreHom T A B}
    (h1 : FreydRel T A B α β) (h2 : FreydRel T A B β γ) : FreydRel T A B α γ := by
  rcases h1 with ⟨s₁, hs₁⟩
  rcases h2 with ⟨s₂, hs₂⟩
  refine ⟨T.add s₁ s₂, ?_⟩
  rw [T.comp_add, hs₁, hs₂, T.add_assoc, ← T.add_assoc (T.neg β.fTgt) β.fTgt, pa_neg_add, T.zero_add]

private def freydSetoid (T : PreAddCat) (A B : FreydObj T) : Setoid (FreydPreHom T A B) where
  r := FreydRel T A B
  iseqv := ⟨freydRel_refl T A B, freydRel_symm T A B, freydRel_trans T A B⟩

private def freydId (T : PreAddCat) (A : FreydObj T) : FreydPreHom T A A where
  fSrc := T.id A.src
  fTgt := T.id A.tgt
  comm := by rw [T.comp_id, T.id_comp]

private def freydComp (T : PreAddCat) {A B C : FreydObj T}
    (β : FreydPreHom T B C) (α : FreydPreHom T A B) : FreydPreHom T A C where
  fSrc := T.comp β.fSrc α.fSrc
  fTgt := T.comp β.fTgt α.fTgt
  comm := by rw [← T.comp_assoc, β.comm, T.comp_assoc, α.comm, ← T.comp_assoc]

private def freydZero (T : PreAddCat) (A B : FreydObj T) : FreydPreHom T A B where
  fSrc := T.zero A.src B.src
  fTgt := T.zero A.tgt B.tgt
  comm := by rw [T.comp_zero, T.zero_comp]

private def freydAdd (T : PreAddCat) {A B : FreydObj T}
    (α β : FreydPreHom T A B) : FreydPreHom T A B where
  fSrc := T.add α.fSrc β.fSrc
  fTgt := T.add α.fTgt β.fTgt
  comm := by rw [T.comp_add, α.comm, β.comm, ← T.add_comp]

private def freydNeg (T : PreAddCat) {A B : FreydObj T}
    (α : FreydPreHom T A B) : FreydPreHom T A B where
  fSrc := T.neg α.fSrc
  fTgt := T.neg α.fTgt
  comm := by rw [pa_comp_neg, α.comm, pa_neg_comp]

private lemma freydRel_comp (T : PreAddCat) {A B C : FreydObj T}
    {β₁ β₂ : FreydPreHom T B C} {α₁ α₂ : FreydPreHom T A B}
    (hβ : FreydRel T B C β₁ β₂) (hα : FreydRel T A B α₁ α₂) :
    FreydRel T A C (freydComp T β₁ α₁) (freydComp T β₂ α₂) := by
  rcases hβ with ⟨sβ, hsβ⟩
  rcases hα with ⟨sα, hsα⟩
  refine ⟨T.add (T.comp sβ α₁.fTgt) (T.comp β₂.fSrc sα), ?_⟩
  dsimp only [freydComp]
  rw [T.comp_add, ← T.comp_assoc, hsβ, ← T.comp_assoc, β₂.comm, T.comp_assoc, hsα]
  rw [T.add_comp, pa_neg_comp, T.comp_add, pa_comp_neg]
  rw [T.add_assoc, ← T.add_assoc (T.neg (T.comp β₂.fTgt α₁.fTgt)) (T.comp β₂.fTgt α₁.fTgt),
      pa_neg_add, T.zero_add]

private lemma freydRel_add (T : PreAddCat) {A B : FreydObj T}
    {α₁ α₂ β₁ β₂ : FreydPreHom T A B}
    (hα : FreydRel T A B α₁ α₂) (hβ : FreydRel T A B β₁ β₂) :
    FreydRel T A B (freydAdd T α₁ β₁) (freydAdd T α₂ β₂) := by
  rcases hα with ⟨s₁, hs₁⟩
  rcases hβ with ⟨s₂, hs₂⟩
  refine ⟨T.add s₁ s₂, ?_⟩
  dsimp only [freydAdd]
  rw [T.comp_add, hs₁, hs₂, pa_neg_add_distrib]
  rw [T.add_assoc, T.add_assoc, ← T.add_assoc β₁.fTgt (T.neg α₂.fTgt),
      T.add_comm β₁.fTgt (T.neg α₂.fTgt), T.add_assoc (T.neg α₂.fTgt) β₁.fTgt]

private lemma freydRel_neg (T : PreAddCat) {A B : FreydObj T}
    {α β : FreydPreHom T A B} (h : FreydRel T A B α β) :
    FreydRel T A B (freydNeg T α) (freydNeg T β) := by
  rcases h with ⟨s, hs⟩
  refine ⟨T.neg s, ?_⟩
  dsimp only [freydNeg]
  rw [pa_comp_neg, hs, pa_neg_add_distrib]

private def freydZeroObj (T : PreAddCat) : FreydObj T :=
  ⟨T.zeroObj, T.zeroObj, T.zero T.zeroObj T.zeroObj⟩

private def freydCat (T : PreAddCat) : PreAddCat where
  Obj := FreydObj T
  Hom A B := Quotient (freydSetoid T A B)
  id A := Quotient.mk (freydSetoid T A A) (freydId T A)
  comp {A B C} := Quotient.lift₂
    (fun β α => Quotient.mk (freydSetoid T A C) (freydComp T β α))
    (fun _ _ _ _ hβ hα => Quotient.sound (freydRel_comp T hβ hα))
  id_comp α := by
    induction α using Quotient.ind with
    | _ α' =>
      exact Quotient.sound ⟨T.zero _ _, by dsimp only [freydComp, freydId]; rw [T.comp_zero, T.id_comp, T.add_neg]⟩
  comp_id α := by
    induction α using Quotient.ind with
    | _ α' =>
      exact Quotient.sound ⟨T.zero _ _, by dsimp only [freydComp, freydId]; rw [T.comp_zero, T.comp_id, T.add_neg]⟩
  comp_assoc γ β α := by
    induction γ using Quotient.ind with
    | _ γ' =>
      induction β using Quotient.ind with
      | _ β' =>
        induction α using Quotient.ind with
        | _ α' =>
          exact Quotient.sound ⟨T.zero _ _, by dsimp only [freydComp]; rw [T.comp_zero, T.comp_assoc, T.add_neg]⟩
  zero A B := Quotient.mk (freydSetoid T A B) (freydZero T A B)
  add {A B} := Quotient.lift₂
    (fun α β => Quotient.mk (freydSetoid T A B) (freydAdd T α β))
    (fun _ _ _ _ hα hβ => Quotient.sound (freydRel_add T hα hβ))
  neg {A B} := Quotient.lift
    (fun α => Quotient.mk (freydSetoid T A B) (freydNeg T α))
    (fun _ _ h => Quotient.sound (freydRel_neg T h))
  add_assoc α β γ := by
    induction α using Quotient.ind with
    | _ α' =>
      induction β using Quotient.ind with
      | _ β' =>
        induction γ using Quotient.ind with
        | _ γ' =>
          exact Quotient.sound ⟨T.zero _ _, by dsimp only [freydAdd]; rw [T.comp_zero, T.add_assoc α'.fTgt β'.fTgt γ'.fTgt, T.add_neg]⟩
  add_comm α β := by
    induction α using Quotient.ind with
    | _ α' =>
      induction β using Quotient.ind with
      | _ β' =>
        exact Quotient.sound ⟨T.zero _ _, by dsimp only [freydAdd]; rw [T.comp_zero, T.add_comm α'.fTgt β'.fTgt, T.add_neg]⟩
  zero_add α := by
    induction α using Quotient.ind with
    | _ α' =>
      exact Quotient.sound ⟨T.zero _ _, by dsimp only [freydAdd, freydZero]; rw [T.comp_zero, T.zero_add, T.add_neg]⟩
  add_neg α := by
    induction α using Quotient.ind with
    | _ α' =>
      exact Quotient.sound ⟨T.zero _ _, by dsimp only [freydAdd, freydNeg, freydZero]; rw [T.comp_zero, T.add_neg, T.add_neg]⟩
  comp_zero β := by
    induction β using Quotient.ind with
    | _ β' =>
      exact Quotient.sound ⟨T.zero _ _, by dsimp only [freydComp, freydZero]; rw [T.comp_zero, T.comp_zero, T.add_neg]⟩
  zero_comp α := by
    induction α using Quotient.ind with
    | _ α' =>
      exact Quotient.sound ⟨T.zero _ _, by dsimp only [freydComp, freydZero]; rw [T.comp_zero, T.zero_comp, T.add_neg]⟩
  comp_add γ α β := by
    induction γ using Quotient.ind with
    | _ γ' =>
      induction α using Quotient.ind with
      | _ α' =>
        induction β using Quotient.ind with
        | _ β' =>
          exact Quotient.sound ⟨T.zero _ _, by dsimp only [freydComp, freydAdd]; rw [T.comp_zero, T.comp_add, T.add_neg]⟩
  add_comp α β γ := by
    induction α using Quotient.ind with
    | _ α' =>
      induction β using Quotient.ind with
      | _ β' =>
        induction γ using Quotient.ind with
        | _ γ' =>
          exact Quotient.sound ⟨T.zero _ _, by dsimp only [freydComp, freydAdd]; rw [T.comp_zero, T.add_comp, T.add_neg]⟩
  zeroObj := freydZeroObj T
  zeroObj_hom_left B α := by
    induction α using Quotient.ind with
    | _ α' =>
      exact Quotient.sound ⟨T.zero _ _, by
        dsimp only [freydZeroObj, freydZero]
        rw [T.comp_zero, T.zeroObj_hom_left B.tgt α'.fTgt, T.add_neg]⟩
  zeroObj_hom_right A α := by
    induction α using Quotient.ind with
    | _ α' =>
      exact Quotient.sound ⟨T.zero _ _, by
        dsimp only [freydZeroObj, freydZero]
        rw [T.comp_zero, T.zeroObj_hom_right A.tgt α'.fTgt, T.add_neg]⟩

private abbrev freydEmbedObj (T : PreAddCat) (X : T.Obj) : FreydObj T :=
  ⟨T.zeroObj, X, T.zero T.zeroObj X⟩

private def freydEmbedPreHom (T : PreAddCat) {X Y : T.Obj} (f : T.Hom X Y) :
    FreydPreHom T (freydEmbedObj T X) (freydEmbedObj T Y) where
  fSrc := T.zero T.zeroObj T.zeroObj
  fTgt := f
  comm := by dsimp only [freydEmbedObj]; rw [T.comp_zero, T.comp_zero]

private def freydEmbed (T : PreAddCat) : AddFunctor T (freydCat T) where
  obj := freydEmbedObj T
  map f := Quotient.mk (freydSetoid T _ _) (freydEmbedPreHom T f)
  map_id X := Quotient.sound
    ⟨T.zero _ _, by dsimp only [freydEmbedPreHom, freydId]; rw [T.comp_zero, T.add_neg]⟩
  map_comp g f := Quotient.sound
    ⟨T.zero _ _, by dsimp only [freydEmbedPreHom, freydComp]; rw [T.comp_zero, T.add_neg]⟩
  map_add f g := Quotient.sound
    ⟨T.zero _ _, by dsimp only [freydEmbedPreHom, freydAdd]; rw [T.comp_zero, T.add_neg]⟩
  map_zero X Y := Quotient.sound
    ⟨T.zero _ _, by dsimp only [freydEmbedPreHom, freydZero]; rw [T.comp_zero, T.add_neg]⟩

private def freydCokernelProj (T : PreAddCat) (A : FreydObj T) :
    FreydPreHom T (freydEmbedObj T A.tgt) A where
  fSrc := T.zero T.zeroObj A.src
  fTgt := T.id A.tgt
  comm := by dsimp only [freydEmbedObj]; rw [T.comp_zero, T.comp_zero]

private def mkFreydEnvelopeData (T : PreAddCat) : FreydEnvelopeData T where
  cat := freydCat T
  mkObj A := A
  mkObj_surj M := ⟨M, rfl⟩
  mkHom α := Quotient.mk (freydSetoid T _ _) α
  mkHom_ker α β := ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  embed := freydEmbed T
  embed_full {X Y} h := by
    change Quotient (freydSetoid T (freydEmbedObj T X) (freydEmbedObj T Y)) at h
    induction h using Quotient.ind with
    | _ α =>
      exact ⟨α.fTgt, Quotient.sound
        ⟨T.zero _ _, by dsimp only [freydEmbedPreHom]; rw [T.comp_zero, T.add_neg]⟩⟩
  embed_faithful {X Y} f g h := by
    have hrel : FreydRel T (freydEmbedObj T X) (freydEmbedObj T Y)
        (freydEmbedPreHom T f) (freydEmbedPreHom T g) := Quotient.exact h
    rcases hrel with ⟨s, hs⟩
    dsimp only [freydEmbedObj, freydEmbedPreHom] at hs
    rw [T.zero_comp] at hs
    exact pa_sub_eq_zero T hs.symm
  cokernel_proj A := Quotient.mk (freydSetoid T _ _) (freydCokernelProj T A)
  cokernel_zero A := Quotient.sound
    ⟨T.id A.src, by
      dsimp only [freydComp, freydCokernelProj, freydEmbedPreHom, freydZero, freydEmbed, freydEmbedObj]
      rw [T.comp_id, T.id_comp, pa_neg_zero, pa_add_zero]⟩
  cokernel_univ A B ψ hψ := by
    change FreydObj T at B
    change Quotient (freydSetoid T (freydEmbedObj T A.tgt) B) at ψ
    induction ψ using Quotient.ind with
    | _ ψ' =>
    have hrel : FreydRel T (freydEmbedObj T A.src) B
        (freydComp T ψ' (freydEmbedPreHom T A.mor)) (freydZero T (freydEmbedObj T A.src) B) :=
      Quotient.exact hψ
    rcases hrel with ⟨s, hs⟩
    dsimp only [freydComp, freydEmbedPreHom, freydZero, freydEmbedObj] at hs
    rw [pa_neg_zero, pa_add_zero] at hs
    let χ' : FreydPreHom T A B :=
      { fSrc := s
        fTgt := ψ'.fTgt
        comm := hs }
    refine ⟨Quotient.mk (freydSetoid T A B) χ', ?_, ?_⟩
    · apply Quotient.sound
      refine ⟨T.zero _ _, ?_⟩
      dsimp only [freydComp, freydCokernelProj, freydEmbed, freydEmbedObj, χ']
      rw [T.comp_zero, T.comp_id, T.add_neg]
    · intro χ'' hχ''
      change Quotient (freydSetoid T A B) at χ''
      induction χ'' using Quotient.ind with
      | _ χ0 =>
      have hrel2 : FreydRel T (freydEmbedObj T A.tgt) B
          (freydComp T χ0 (freydCokernelProj T A)) ψ' := Quotient.exact hχ''
      rcases hrel2 with ⟨t, ht⟩
      dsimp only [freydComp, freydCokernelProj, freydEmbedObj] at ht
      rw [T.comp_id] at ht
      exact Quotient.sound ⟨t, ht⟩

-- Part 3: Collapse of stmod(mod(T)) on split categories

private lemma split_freyd_id_factors (T : PreAddCat) (hsplit : IsSplitPreAdd T) (A : FreydObj T) :
    FactorIdeal (freydCat T) (fun M => ∃ X : T.Obj, M = (freydEmbed T).obj X) ((freydCat T).id A) := by
  rcases hsplit A.mor with ⟨C, p, i, s, hpf, hpi, hsplit_eq⟩
  let α : FreydPreHom T A (freydEmbedObj T C) :=
    { fSrc := T.zero A.src T.zeroObj
      fTgt := p
      comm := by dsimp only [freydEmbedObj]; rw [T.comp_zero, hpf] }
  let β : FreydPreHom T (freydEmbedObj T C) A :=
    { fSrc := T.zero T.zeroObj A.src
      fTgt := i
      comm := by dsimp only [freydEmbedObj]; rw [T.comp_zero, T.comp_zero] }
  have hcomp_eq : (freydCat T).comp (Quotient.mk (freydSetoid T _ _) β)
      (Quotient.mk (freydSetoid T _ _) α) = (freydCat T).id A := by
    apply Quotient.sound
    refine ⟨T.neg s, ?_⟩
    dsimp only [freydComp, freydId, freydEmbedObj, α, β]
    rw [pa_comp_neg]
    apply pa_add_left_cancel T (f := T.comp A.mor s)
    rw [T.add_neg, ← T.add_assoc, hsplit_eq, T.add_neg]
  rw [← hcomp_eq]
  exact FactorIdeal.factor (A := freydCat T)
    (P := fun M => ∃ X : T.Obj, M = (freydEmbed T).obj X)
    (p := freydEmbedObj T C) ⟨C, rfl⟩
    (Quotient.mk (freydSetoid T _ _) β)
    (Quotient.mk (freydSetoid T _ _) α)

private lemma split_stmod_mod_zero (T : PreAddCat) (hsplit : IsSplitPreAdd T) (A : (freydCat T).Obj) :
    (stableCat (freydCat T) (fun M => ∃ X : T.Obj, M = (freydEmbed T).obj X)).id A =
      (stableCat (freydCat T) (fun M => ∃ X : T.Obj, M = (freydEmbed T).obj X)).zero A A := by
  apply Quotient.sound
  show StableRel (freydCat T) (fun M => ∃ X : T.Obj, M = (freydEmbed T).obj X)
    ((freydCat T).id A) ((freydCat T).zero A A)
  unfold StableRel
  rw [pa_neg_zero, pa_add_zero]
  exact split_freyd_id_factors T hsplit A

-- Part 4: Non-trivial split preadditive category witness (skeleton of {0, F_2})

private def boolHom (X Y : Bool) : Type :=
  match X, Y with
  | true, true => Bool
  | _, _ => PUnit

private def boolId (X : Bool) : boolHom X X :=
  match X with
  | true => true
  | false => PUnit.unit

private def boolZero (X Y : Bool) : boolHom X Y :=
  match X, Y with
  | true, true => false
  | false, _ => PUnit.unit
  | true, false => PUnit.unit

private def boolComp {X Y Z : Bool} : boolHom Y Z → boolHom X Y → boolHom X Z :=
  match X, Y, Z with
  | true, true, true => fun g f => and g f
  | true, false, true => fun _ _ => false
  | false, _, _ => fun _ _ => PUnit.unit
  | true, _, false => fun _ _ => PUnit.unit

private def boolAdd {X Y : Bool} : boolHom X Y → boolHom X Y → boolHom X Y :=
  match X, Y with
  | true, true => fun f g => xor f g
  | false, _ => fun _ _ => PUnit.unit
  | true, false => fun _ _ => PUnit.unit

private def boolPreAddCat : PreAddCat where
  Obj := Bool
  Hom := boolHom
  id := boolId
  comp := boolComp
  id_comp {X Y} f := by cases X <;> cases Y <;> cases f <;> rfl
  comp_id {X Y} f := by cases X <;> cases Y <;> cases f <;> rfl
  comp_assoc {W X Y Z} h g f := by
    cases W <;> cases X <;> cases Y <;> cases Z <;> cases h <;> cases g <;> cases f <;> rfl
  zero := boolZero
  add := boolAdd
  neg {X Y} f := f
  add_assoc {X Y} f g h := by
    cases X <;> cases Y <;> cases f <;> cases g <;> cases h <;> rfl
  add_comm {X Y} f g := by
    cases X <;> cases Y <;> cases f <;> cases g <;> rfl
  zero_add {X Y} f := by cases X <;> cases Y <;> cases f <;> rfl
  add_neg {X Y} f := by cases X <;> cases Y <;> cases f <;> rfl
  comp_zero {X Y Z} f := by cases X <;> cases Y <;> cases Z <;> cases f <;> rfl
  zero_comp {X Y Z} f := by cases X <;> cases Y <;> cases Z <;> cases f <;> rfl
  comp_add {X Y Z} h f g := by
    cases X <;> cases Y <;> cases Z <;> cases h <;> cases f <;> cases g <;> rfl
  add_comp {X Y Z} f g h := by
    cases X <;> cases Y <;> cases Z <;> cases f <;> cases g <;> cases h <;> rfl
  zeroObj := false
  zeroObj_hom_left X f := by cases X <;> cases f <;> rfl
  zeroObj_hom_right X f := by cases X <;> cases f <;> rfl

private lemma boolPreAddCat_split : IsSplitPreAdd boolPreAddCat := by
  intro X Y f
  cases X <;> cases Y
  · exact ⟨false, PUnit.unit, PUnit.unit, PUnit.unit, rfl, rfl, rfl⟩
  · exact ⟨true, true, true, PUnit.unit, rfl, rfl, rfl⟩
  · exact ⟨false, PUnit.unit, PUnit.unit, PUnit.unit, rfl, rfl, rfl⟩
  · cases f
    · exact ⟨true, true, true, false, rfl, rfl, rfl⟩
    · exact ⟨false, PUnit.unit, PUnit.unit, true, rfl, rfl, rfl⟩

private lemma boolPreAddCat_nontrivial : IsNonTrivial boolPreAddCat :=
  ⟨true, fun h => Bool.noConfusion h⟩

end OMA.P_mo_466899

theorem OMA.solution : type_of% @OMA.S_mo_466899.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A P
    exact ⟨OMA.P_mo_466899.mkStableQuotientData A P⟩
  · intro T
    refine ⟨OMA.P_mo_466899.mkFreydEnvelopeData T,
      OMA.P_mo_466899.mkStableQuotientData (OMA.P_mo_466899.mkFreydEnvelopeData T).cat
        (fun A => ∃ X : T.Obj, A = (OMA.P_mo_466899.mkFreydEnvelopeData T).embed.obj X),
      ?_, ?_, ?_⟩
    · intro X
      rw [(OMA.P_mo_466899.mkFreydEnvelopeData T).embed.map_id,
          (OMA.P_mo_466899.mkStableQuotientData (OMA.P_mo_466899.mkFreydEnvelopeData T).cat
            (fun A => ∃ X : T.Obj, A = (OMA.P_mo_466899.mkFreydEnvelopeData T).embed.obj X)).quot.map_id]
      exact (OMA.P_mo_466899.mkStableQuotientData (OMA.P_mo_466899.mkFreydEnvelopeData T).cat
        (fun A => ∃ X : T.Obj, A = (OMA.P_mo_466899.mkFreydEnvelopeData T).embed.obj X)).kills_P
        ((OMA.P_mo_466899.mkFreydEnvelopeData T).embed.obj X) ⟨X, rfl⟩
    · intro hsplit A
      dsimp only [OMA.P_mo_466899.mkStableQuotientData, OMA.P_mo_466899.mkFreydEnvelopeData] at A ⊢
      exact OMA.P_mo_466899.split_stmod_mod_zero T hsplit A
    · intro hsplit ⟨X, hX⟩ ⟨η, hfaith⟩
      dsimp only [OMA.P_mo_466899.mkStableQuotientData, OMA.P_mo_466899.mkFreydEnvelopeData] at η hfaith
      have hcol : (OMA.P_mo_466899.stableCat (OMA.P_mo_466899.freydCat T)
          (fun M => ∃ Y : T.Obj, M = (OMA.P_mo_466899.freydEmbed T).obj Y)).id (η.obj X) =
        (OMA.P_mo_466899.stableCat (OMA.P_mo_466899.freydCat T)
          (fun M => ∃ Y : T.Obj, M = (OMA.P_mo_466899.freydEmbed T).obj Y)).zero (η.obj X) (η.obj X) :=
        OMA.P_mo_466899.split_stmod_mod_zero T hsplit (η.obj X)
      have heq : η.map (T.id X) = η.map (T.zero X X) := by
        rw [η.map_id, η.map_zero]
        exact hcol
      exact hX (hfaith (T.id X) (T.zero X X) heq)
  · exact ⟨OMA.P_mo_466899.boolPreAddCat,
      OMA.P_mo_466899.boolPreAddCat_split,
      OMA.P_mo_466899.boolPreAddCat_nontrivial⟩
