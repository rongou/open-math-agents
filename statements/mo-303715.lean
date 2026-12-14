import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_303715

/-- Transport a 2-cell along equalities of its source and target 1-cells. -/
def cast2 {α : Type*} {Cell : α → α → Type*} {f f' g g' : α}
    (hf : f = f') (hg : g = g') (a : Cell f g) : Cell f' g' :=
  hf ▸ hg ▸ a

/-- A strict 2-category with 0-cells, 1-cells, and 2-cells. -/
structure Strict2Cat where
  Obj : Type 1
  Hom1 : Obj → Obj → Type
  id1 : (X : Obj) → Hom1 X X
  comp1 : {X Y Z : Obj} → Hom1 Y Z → Hom1 X Y → Hom1 X Z
  comp1_id_left : ∀ {X Y : Obj} (f : Hom1 X Y), comp1 (id1 Y) f = f
  comp1_id_right : ∀ {X Y : Obj} (f : Hom1 X Y), comp1 f (id1 X) = f
  comp1_assoc : ∀ {W X Y Z : Obj} (h : Hom1 Y Z) (g : Hom1 X Y) (f : Hom1 W X),
    comp1 h (comp1 g f) = comp1 (comp1 h g) f
  Cell2 : {X Y : Obj} → Hom1 X Y → Hom1 X Y → Type
  id2 : {X Y : Obj} → (f : Hom1 X Y) → Cell2 f f
  vcomp : {X Y : Obj} → {f g h : Hom1 X Y} → Cell2 g h → Cell2 f g → Cell2 f h
  vcomp_id_left : ∀ {X Y : Obj} {f g : Hom1 X Y} (a : Cell2 f g), vcomp (id2 g) a = a
  vcomp_id_right : ∀ {X Y : Obj} {f g : Hom1 X Y} (a : Cell2 f g), vcomp a (id2 f) = a
  vcomp_assoc : ∀ {X Y : Obj} {f g h k : Hom1 X Y} (c : Cell2 h k) (b : Cell2 g h) (a : Cell2 f g),
    vcomp c (vcomp b a) = vcomp (vcomp c b) a
  hcomp : {X Y Z : Obj} → {f₁ f₂ : Hom1 X Y} → {g₁ g₂ : Hom1 Y Z} →
    Cell2 g₁ g₂ → Cell2 f₁ f₂ → Cell2 (comp1 g₁ f₁) (comp1 g₂ f₂)
  hcomp_id2 : ∀ {X Y Z : Obj} (g : Hom1 Y Z) (f : Hom1 X Y),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {X Y Z : Obj} {f₁ f₂ f₃ : Hom1 X Y} {g₁ g₂ g₃ : Hom1 Y Z}
    (b₂ : Cell2 g₂ g₃) (b₁ : Cell2 g₁ g₂) (a₂ : Cell2 f₂ f₃) (a₁ : Cell2 f₁ f₂),
    vcomp (hcomp b₂ a₂) (hcomp b₁ a₁) = hcomp (vcomp b₂ b₁) (vcomp a₂ a₁)
  hcomp_id1_left : ∀ {X Y : Obj} {f g : Hom1 X Y} (a : Cell2 f g),
    hcomp (id2 (id1 Y)) a = cast2 (comp1_id_left f).symm (comp1_id_left g).symm a
  hcomp_id1_right : ∀ {X Y : Obj} {f g : Hom1 X Y} (a : Cell2 f g),
    hcomp a (id2 (id1 X)) = cast2 (comp1_id_right f).symm (comp1_id_right g).symm a
  hcomp_assoc : ∀ {W X Y Z : Obj} {f₁ f₂ : Hom1 W X} {g₁ g₂ : Hom1 X Y} {h₁ h₂ : Hom1 Y Z}
    (c : Cell2 h₁ h₂) (b : Cell2 g₁ g₂) (a : Cell2 f₁ f₂),
    hcomp c (hcomp b a) =
      cast2 (comp1_assoc h₁ g₁ f₁).symm (comp1_assoc h₂ g₂ f₂).symm (hcomp (hcomp c b) a)

/-- A strict 2-monad (T, eta, mu) on a strict 2-category C. -/
structure Strict2Monad (C : Strict2Cat) where
  obj : C.Obj → C.Obj
  map1 : {X Y : C.Obj} → C.Hom1 X Y → C.Hom1 (obj X) (obj Y)
  map1_id : ∀ (X : C.Obj), map1 (C.id1 X) = C.id1 (obj X)
  map1_comp : ∀ {X Y Z : C.Obj} (g : C.Hom1 Y Z) (f : C.Hom1 X Y),
    map1 (C.comp1 g f) = C.comp1 (map1 g) (map1 f)
  map2 : {X Y : C.Obj} → {f g : C.Hom1 X Y} → C.Cell2 f g → C.Cell2 (map1 f) (map1 g)
  map2_id : ∀ {X Y : C.Obj} (f : C.Hom1 X Y), map2 (C.id2 f) = C.id2 (map1 f)
  map2_vcomp : ∀ {X Y : C.Obj} {f g h : C.Hom1 X Y} (b : C.Cell2 g h) (a : C.Cell2 f g),
    map2 (C.vcomp b a) = C.vcomp (map2 b) (map2 a)
  map2_hcomp : ∀ {X Y Z : C.Obj} {f₁ f₂ : C.Hom1 X Y} {g₁ g₂ : C.Hom1 Y Z}
    (b : C.Cell2 g₁ g₂) (a : C.Cell2 f₁ f₂),
    map2 (C.hcomp b a) =
      cast2 (map1_comp g₁ f₁).symm (map1_comp g₂ f₂).symm (C.hcomp (map2 b) (map2 a))
  eta : (X : C.Obj) → C.Hom1 X (obj X)
  mu : (X : C.Obj) → C.Hom1 (obj (obj X)) (obj X)
  eta_nat1 : ∀ {X Y : C.Obj} (f : C.Hom1 X Y),
    C.comp1 (map1 f) (eta X) = C.comp1 (eta Y) f
  eta_nat2 : ∀ {X Y : C.Obj} {f g : C.Hom1 X Y} (a : C.Cell2 f g),
    C.hcomp (map2 a) (C.id2 (eta X)) =
      cast2 (eta_nat1 f).symm (eta_nat1 g).symm (C.hcomp (C.id2 (eta Y)) a)
  mu_nat1 : ∀ {X Y : C.Obj} (f : C.Hom1 X Y),
    C.comp1 (map1 f) (mu X) = C.comp1 (mu Y) (map1 (map1 f))
  mu_nat2 : ∀ {X Y : C.Obj} {f g : C.Hom1 X Y} (a : C.Cell2 f g),
    C.hcomp (map2 a) (C.id2 (mu X)) =
      cast2 (mu_nat1 f).symm (mu_nat1 g).symm (C.hcomp (C.id2 (mu Y)) (map2 (map2 a)))
  mu_eta_left : ∀ (X : C.Obj), C.comp1 (mu X) (eta (obj X)) = C.id1 (obj X)
  mu_eta_right : ∀ (X : C.Obj), C.comp1 (mu X) (map1 (eta X)) = C.id1 (obj X)
  mu_assoc : ∀ (X : C.Obj), C.comp1 (mu X) (mu (obj X)) = C.comp1 (mu X) (map1 (mu X))

/-- A monad on a 0-cell A inside a strict 2-category C. -/
structure MonadIn (C : Strict2Cat) (A : C.Obj) where
  endo : C.Hom1 A A
  unit : C.Cell2 (C.id1 A) endo
  mult : C.Cell2 (C.comp1 endo endo) endo
  unit_left : C.vcomp mult (C.hcomp unit (C.id2 endo)) =
    cast2 (C.comp1_id_left endo).symm rfl (C.id2 endo)
  unit_right : C.vcomp mult (C.hcomp (C.id2 endo) unit) =
    cast2 (C.comp1_id_right endo).symm rfl (C.id2 endo)
  assoc : C.vcomp mult (C.hcomp mult (C.id2 endo)) =
    C.vcomp mult (cast2 (C.comp1_assoc endo endo endo) rfl (C.hcomp (C.id2 endo) mult))

/-- Kleisli 1-cell composition g bullet f = mu_Z o Tg o f. -/
def klComp1 {C : Strict2Cat} (T : Strict2Monad C) {X Y Z : C.Obj}
    (g : C.Hom1 Y (T.obj Z)) (f : C.Hom1 X (T.obj Y)) : C.Hom1 X (T.obj Z) :=
  C.comp1 (T.mu Z) (C.comp1 (T.map1 g) f)

/-- Kleisli 2-cell horizontal composition b boxminus_Kl a = mu_Z * (Tb boxminus a). -/
def klHcomp {C : Strict2Cat} (T : Strict2Monad C) {X Y Z : C.Obj}
    {f₁ f₂ : C.Hom1 X (T.obj Y)} {g₁ g₂ : C.Hom1 Y (T.obj Z)}
    (b : C.Cell2 g₁ g₂) (a : C.Cell2 f₁ f₂) :
    C.Cell2 (klComp1 T g₁ f₁) (klComp1 T g₂ f₂) :=
  C.hcomp (C.id2 (T.mu Z)) (C.hcomp (T.map2 b) a)

/-- A monad on A inside the Kleisli 2-category Kl(T). -/
structure KleisliMonad {C : Strict2Cat} (T : Strict2Monad C) (A : C.Obj) where
  endo : C.Hom1 A (T.obj A)
  unit : C.Cell2 (T.eta A) endo
  mult : C.Cell2 (klComp1 T endo endo) endo
  unit_left : C.vcomp mult (klHcomp T unit (C.id2 endo)) =
    cast2 (by rw [klComp1, C.comp1_assoc, T.mu_eta_right, C.comp1_id_left] :
      klComp1 T (T.eta A) endo = endo).symm
      rfl (C.id2 endo)
  unit_right : C.vcomp mult (klHcomp T (C.id2 endo) unit) =
    cast2 (by rw [klComp1, T.eta_nat1, C.comp1_assoc, T.mu_eta_left, C.comp1_id_left] :
      klComp1 T endo (T.eta A) = endo).symm
      rfl (C.id2 endo)
  assoc : C.vcomp mult (klHcomp T mult (C.id2 endo)) =
    C.vcomp mult (cast2
      (by
        calc klComp1 T (klComp1 T endo endo) endo
            = C.comp1 (T.mu A) (C.comp1 (C.comp1 (T.map1 (T.mu A)) (C.comp1 (T.map1 (T.map1 endo)) (T.map1 endo))) endo) := by
                dsimp only [klComp1]; rw [T.map1_comp, T.map1_comp]
          _ = C.comp1 (C.comp1 (T.mu A) (T.map1 (T.mu A))) (C.comp1 (T.map1 (T.map1 endo)) (C.comp1 (T.map1 endo) endo)) := by
                simp only [C.comp1_assoc]
          _ = C.comp1 (C.comp1 (T.mu A) (T.mu (T.obj A))) (C.comp1 (T.map1 (T.map1 endo)) (C.comp1 (T.map1 endo) endo)) := by
                rw [← T.mu_assoc]
          _ = C.comp1 (T.mu A) (C.comp1 (C.comp1 (T.mu (T.obj A)) (T.map1 (T.map1 endo))) (C.comp1 (T.map1 endo) endo)) := by
                simp only [C.comp1_assoc]
          _ = C.comp1 (T.mu A) (C.comp1 (C.comp1 (T.map1 endo) (T.mu A)) (C.comp1 (T.map1 endo) endo)) := by
                rw [← T.mu_nat1]
          _ = klComp1 T endo (klComp1 T endo endo) := by
                dsimp only [klComp1]; simp only [C.comp1_assoc] :
        klComp1 T (klComp1 T endo endo) endo = klComp1 T endo (klComp1 T endo endo)).symm
      rfl (klHcomp T (C.id2 endo) mult))

/-- A monad on the free T-algebra (TA, mu_A) inside the Eilenberg-Moore 2-category EM(T):
a monad (M, iota, theta) on TA in C whose endomorphism, unit, and multiplication
are strict T-algebra morphisms and 2-cells. -/
structure EMFreeMonad {C : Strict2Cat} (T : Strict2Monad C) (A : C.Obj) where
  monad : MonadIn C (T.obj A)
  endo_alg : C.comp1 monad.endo (T.mu A) = C.comp1 (T.mu A) (T.map1 monad.endo)
  unit_alg : C.hcomp monad.unit (C.id2 (T.mu A)) =
    cast2 (by rw [C.comp1_id_left, T.map1_id, C.comp1_id_right] :
      C.comp1 (C.id1 (T.obj A)) (T.mu A) = C.comp1 (T.mu A) (T.map1 (C.id1 (T.obj A)))).symm
      endo_alg.symm
      (C.hcomp (C.id2 (T.mu A)) (T.map2 monad.unit))
  mult_alg : C.hcomp monad.mult (C.id2 (T.mu A)) =
    cast2 (by rw [← C.comp1_assoc, endo_alg, C.comp1_assoc, endo_alg, ← C.comp1_assoc, ← T.map1_comp] :
      C.comp1 (C.comp1 monad.endo monad.endo) (T.mu A) =
        C.comp1 (T.mu A) (T.map1 (C.comp1 monad.endo monad.endo))).symm
      endo_alg.symm
      (C.hcomp (C.id2 (T.mu A)) (T.map2 monad.mult))

/-- A preorder object in the concrete strict 2-category Preord. -/
structure PreordObj where
  carrier : Type
  le : carrier → carrier → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z

/-- A monotone map between preorders. -/
structure MonotoneMap (A B : PreordObj) where
  toFun : A.carrier → B.carrier
  monotone : ∀ {x y}, A.le x y → B.le (toFun x) (toFun y)

/-- Downward-closed subsets of a preorder A. -/
structure Downset (A : PreordObj) where
  mem : A.carrier → Prop
  down_closed : ∀ {x y}, A.le x y → mem y → mem x

/-- A coarsening preorder (promonad) on a preorder A: a preorder relation extending A.le. -/
structure CoarseningPreorder (A : PreordObj) where
  rel : A.carrier → A.carrier → Prop
  extends_le : ∀ {x y}, A.le x y → rel x y
  rel_trans : ∀ {x y z}, rel x y → rel y z → rel x z

/-- The concrete strict 2-category Preord of preorders, monotone maps, and
pointwise inequalities. -/
def Preord2Cat : Strict2Cat where
  Obj := PreordObj
  Hom1 := MonotoneMap
  id1 := fun _ => ⟨fun x => x, fun h => h⟩
  comp1 := fun g f => ⟨fun x => g.toFun (f.toFun x), fun h => g.monotone (f.monotone h)⟩
  comp1_id_left := fun _ => rfl
  comp1_id_right := fun _ => rfl
  comp1_assoc := fun _ _ _ => rfl
  Cell2 := fun {A B} f g => PLift (∀ x : A.carrier, B.le (f.toFun x) (g.toFun x))
  id2 := fun {_ B} f => ⟨fun x => B.le_refl (f.toFun x)⟩
  vcomp := fun {_ B} _ _ _ b a => ⟨fun x => B.le_trans (a.down x) (b.down x)⟩
  vcomp_id_left := fun _ => rfl
  vcomp_id_right := fun _ => rfl
  vcomp_assoc := fun _ _ _ => rfl
  hcomp := fun {_ _ C} _ f₂ g₁ _ b a =>
    ⟨fun x => C.le_trans (g₁.monotone (a.down x)) (b.down (f₂.toFun x))⟩
  hcomp_id2 := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  hcomp_id1_left := fun _ => rfl
  hcomp_id1_right := fun _ => rfl
  hcomp_assoc := fun _ _ _ => rfl

/-- Preorder structure on Downset A ordered by inclusion. -/
def downsetObj (A : PreordObj) : PreordObj where
  carrier := Downset A
  le := fun U V => ∀ x, U.mem x → V.mem x
  le_refl := fun _ _ h => h
  le_trans := fun h₁ h₂ x hx => h₂ x (h₁ x hx)

/-- The concrete downset 2-monad D on Preord (whose Kleisli 2-category is Poset-Prof). -/
def downsetMonad : Strict2Monad Preord2Cat where
  obj := downsetObj
  map1 := fun {_ B} f =>
    { toFun := fun U =>
        { mem := fun y => ∃ x, U.mem x ∧ B.le y (f.toFun x)
          down_closed := fun hxy ⟨x, hxU, hyf⟩ => ⟨x, hxU, B.le_trans hxy hyf⟩ }
      monotone := fun hUV _ ⟨x, hxU, hyf⟩ => ⟨x, hUV x hxU, hyf⟩ }
  map1_id := fun A => by
    change MonotoneMap.mk _ _ = MonotoneMap.mk _ _
    congr 1; funext U; cases U with
    | mk mem dc =>
      dsimp only; congr 1; funext y
      exact propext ⟨fun ⟨x, hx, hyx⟩ => dc hyx hx, fun hy => ⟨y, hy, A.le_refl y⟩⟩
  map1_comp := fun {_ B C} g f => by
    change MonotoneMap.mk _ _ = MonotoneMap.mk _ _
    congr 1; funext U; dsimp only; congr 1; funext z
    exact propext
      ⟨fun ⟨x, hx, hzg⟩ => ⟨f.toFun x, ⟨x, hx, B.le_refl _⟩, hzg⟩,
       fun ⟨y, ⟨x, hx, hyf⟩, hzg⟩ => ⟨x, hx, C.le_trans hzg (g.monotone hyf)⟩⟩
  map2 := fun {_ B} _ _ a =>
    ⟨fun U y ⟨x, hxU, hyf⟩ => ⟨x, hxU, B.le_trans hyf (a.down x)⟩⟩
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map2_hcomp := fun _ _ => by apply Subsingleton.elim (α := PLift _)
  eta := fun A =>
    { toFun := fun x =>
        { mem := fun y => A.le y x
          down_closed := fun h₁ h₂ => A.le_trans h₁ h₂ }
      monotone := fun hxy _ hzx => A.le_trans hzx hxy }
  mu := fun A =>
    { toFun := fun UU =>
        { mem := fun x => ∃ U, UU.mem U ∧ U.mem x
          down_closed := fun hxy ⟨U, hU, hyU⟩ => ⟨U, hU, U.down_closed hxy hyU⟩ }
      monotone := fun hUU _ ⟨U, hU, hxU⟩ => ⟨U, hUU U hU, hxU⟩ }
  eta_nat1 := fun {A B} f => by
    change MonotoneMap.mk _ _ = MonotoneMap.mk _ _
    congr 1; funext x; dsimp only; change Downset.mk _ _ = Downset.mk _ _
    congr 1; funext y
    exact propext
      ⟨fun ⟨z, hzx, hyf⟩ => B.le_trans hyf (f.monotone hzx),
       fun hyf => ⟨x, A.le_refl x, hyf⟩⟩
  eta_nat2 := fun _ => by apply Subsingleton.elim (α := PLift _)
  mu_nat1 := fun {_ B} f => by
    change MonotoneMap.mk _ _ = MonotoneMap.mk _ _
    congr 1; funext UU; dsimp only; change Downset.mk _ _ = Downset.mk _ _
    congr 1; funext y
    exact propext
      ⟨fun ⟨x, ⟨U, hU, hxU⟩, hyf⟩ =>
        ⟨⟨fun y' => ∃ x', U.mem x' ∧ B.le y' (f.toFun x'),
          fun h₁ ⟨x', hx', h₂⟩ => ⟨x', hx', B.le_trans h₁ h₂⟩⟩,
         ⟨U, hU, fun _ h => h⟩, ⟨x, hxU, hyf⟩⟩,
       fun ⟨V, ⟨U, hU, hVU⟩, hyV⟩ =>
        let ⟨x, hxU, hyf⟩ := hVU y hyV
        ⟨x, ⟨U, hU, hxU⟩, hyf⟩⟩
  mu_nat2 := fun _ => by apply Subsingleton.elim (α := PLift _)
  mu_eta_left := fun A => by
    change MonotoneMap.mk _ _ = MonotoneMap.mk _ _
    congr 1; funext U; cases U with
    | mk mem dc =>
      dsimp only; change Downset.mk _ _ = Downset.mk _ _
      congr 1; funext x
      exact propext
        ⟨fun ⟨V, hVU, hxV⟩ => hVU x hxV,
         fun hxU => ⟨⟨mem, dc⟩, fun _ h => h, hxU⟩⟩
  mu_eta_right := fun A => by
    change MonotoneMap.mk _ _ = MonotoneMap.mk _ _
    congr 1; funext U; cases U with
    | mk mem dc =>
      dsimp only; change Downset.mk _ _ = Downset.mk _ _
      congr 1; funext x
      exact propext
        ⟨fun ⟨V, ⟨y, hyU, hVy⟩, hxV⟩ => dc (hVy x hxV) hyU,
         fun hxU => ⟨⟨fun z => A.le z x, fun h₁ h₂ => A.le_trans h₁ h₂⟩,
           ⟨x, hxU, fun _ h => h⟩, A.le_refl x⟩⟩
  mu_assoc := fun A => by
    change MonotoneMap.mk _ _ = MonotoneMap.mk _ _
    congr 1; funext UUU; dsimp only; change Downset.mk _ _ = Downset.mk _ _
    congr 1; funext x
    exact propext
      ⟨fun ⟨U, ⟨UU, hUU, hU⟩, hxU⟩ =>
        ⟨⟨fun x' => ∃ U', UU.mem U' ∧ U'.mem x',
          fun h₁ ⟨U', hU', h₂⟩ => ⟨U', hU', U'.down_closed h₁ h₂⟩⟩,
         ⟨UU, hUU, fun _ h => h⟩, ⟨U, hU, hxU⟩⟩,
       fun ⟨V, ⟨UU, hUU, hVUU⟩, hxV⟩ =>
        let ⟨U, hU, hxU⟩ := hVUU x hxV
        ⟨U, ⟨UU, hUU, hU⟩, hxU⟩⟩

/-- Answer to MO 303715:
(1) For any strict 2-category C, any strict 2-monad T on C, and any 0-cell A,
monads on A inside the Kleisli 2-category Kl(T) are in canonical bijection with
monads on the free T-algebra (TA, mu_A) inside the Eilenberg-Moore 2-category
EM(T), via Kleisli extension s |-> mu_A o Ts and restriction M |-> M o eta_A.
(2) Concretely, in the 2-category Preord with the downset 2-monad D (whose
Kleisli 2-category is poset profunctors), monads on A in Kl(D) are in canonical
bijection with coarsening preorders (promonads) on A. -/
theorem main :
    (∀ (C : Strict2Cat) (T : Strict2Monad C) (A : C.Obj),
      ∃ e : KleisliMonad T A ≃ EMFreeMonad T A,
        (∀ m : KleisliMonad T A,
          (e m).monad.endo = C.comp1 (T.mu A) (T.map1 m.endo)) ∧
        (∀ n : EMFreeMonad T A,
          (e.symm n).endo = C.comp1 n.monad.endo (T.eta A))) ∧
    (∀ (A : PreordObj),
      ∃ e : KleisliMonad downsetMonad A ≃ CoarseningPreorder A,
        ∀ (m : KleisliMonad downsetMonad A) (x y : A.carrier),
          (e m).rel x y ↔ (m.endo.toFun y).mem x) := by
  sorry

end OMA.S_mo_303715
