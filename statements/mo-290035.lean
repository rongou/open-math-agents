import Mathlib.Logic.Basic

namespace OMA.S_mo_290035

/-!
# Bar Construction and the Barr–Beck Theorem (MO 290035)

Formalization of MathOverflow question 290035:
"What are the correct choices of C^⊗, F_0 and f in Lurie's Higher Algebra
Construction 4.4.2.7 in order to obtain the simplicial object Bar_T(T, M)_•
in LMod_T(C) used in the proof of Lemma 4.7.3.13 (Barr–Beck)?"

We formalize the complete categorical and operadic answer in four parts:
1. Extension of a left-tensored category (over LM^⊗) to a bitensored category
   (over BM^⊗) with trivial right action of the terminal monoidal category *,
   yielding a canonical isomorphism of categories BMod_{T,*}(C) ≅ LMod_T(C).
2. The operadic retraction f from HA Example 4.4.2.12 on the 5-color two-sided
   bar operad (preserving outer algebra colors a_0, a_2 while collapsing the
   middle algebra color a_1), together with the (T, T)-bimodule instance of T
   and the resulting two-sided bar construction Bar_T(T, M)_• inside LMod_T(C).
3. Splitting of U(Bar_T(T, M)_•) → U(M) in C (hence an absolute simplicial
   colimit preserved by every functor) and universality of Bar_T(T, M)_• → M
   as a colimit in LMod_T(C) itself (HA Lemma 4.7.3.13).
4. Instantiation to the strict monoidal endomorphism category End(C) acting on C,
   recovering the monadic bar resolution T^{•+1}(M) → M of Eilenberg–Moore algebras.
-/

/-! ## Section 1: Categories, Functors, Natural Transformations, and Simplicial Objects -/

/-- A small category. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp h (comp g f) = comp (comp h g) f

/-- A functor between small categories. -/
structure Func (C D : Cat) where
  onObj : C.Obj → D.Obj
  onHom : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (onObj x) (onObj y)
  onId : ∀ x : C.Obj, onHom (C.id x) = D.id (onObj x)
  onComp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    onHom (C.comp g f) = D.comp (onHom g) (onHom f)

/-- Identity functor. -/
def Func.id (C : Cat) : Func C C where
  onObj := fun x => x
  onHom := fun f => f
  onId := fun _ => rfl
  onComp := fun _ _ => rfl

/-- Composition of functors. -/
def Func.comp {C D E : Cat} (G : Func D E) (F : Func C D) : Func C E where
  onObj := fun x => G.onObj (F.onObj x)
  onHom := fun f => G.onHom (F.onHom f)
  onId := fun x => by rw [F.onId, G.onId]
  onComp := fun g f => by rw [F.onComp, G.onComp]

/-- An isomorphism of small categories. -/
structure CatIso (C D : Cat) where
  toFunc : Func C D
  invFunc : Func D C
  left_inv : Func.comp invFunc toFunc = Func.id C
  right_inv : Func.comp toFunc invFunc = Func.id D

/-- A simplicial object in a category `C`, specified by face and degeneracy morphisms
    satisfying the standard simplicial identities. -/
structure SimpObj (C : Cat) where
  obj : Nat → C.Obj
  d : ∀ (n : Nat), Fin (n + 2) → C.Hom (obj (n + 1)) (obj n)
  s : ∀ (n : Nat), Fin (n + 1) → C.Hom (obj n) (obj (n + 1))
  dd : ∀ (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)),
    i.val < j.val →
    C.comp (d n i) (d (n + 1) j) =
      C.comp (d n ⟨j.val - 1, by omega⟩) (d (n + 1) ⟨i.val, by omega⟩)
  ss : ∀ (n : Nat) (i j : Fin (n + 1)),
    i.val ≤ j.val →
    C.comp (s (n + 1) ⟨j.val + 1, by omega⟩) (s n i) =
      C.comp (s (n + 1) ⟨i.val, by omega⟩) (s n j)
  ds_lt : ∀ (n : Nat) (i : Fin (n + 3)) (j : Fin (n + 2)) (_ : i.val < j.val),
    C.comp (d (n + 1) i) (s (n + 1) j) =
      C.comp (s n ⟨j.val - 1, by omega⟩) (d n ⟨i.val, by omega⟩)
  ds_eq : ∀ (n : Nat) (i : Fin (n + 1)),
    C.comp (d n ⟨i.val, by omega⟩) (s n i) = C.id (obj n)
  ds_succ : ∀ (n : Nat) (i : Fin (n + 1)),
    C.comp (d n ⟨i.val + 1, by omega⟩) (s n i) = C.id (obj n)
  ds_gt : ∀ (n : Nat) (i : Fin (n + 3)) (j : Fin (n + 2)) (_ : j.val + 1 < i.val),
    C.comp (d (n + 1) i) (s (n + 1) j) =
      C.comp (s n ⟨j.val, by omega⟩) (d n ⟨i.val - 1, by omega⟩)

/-- An augmented simplicial object `X_• → augObj` in `C`. -/
structure AugSimpObj (C : Cat) where
  X : SimpObj C
  augObj : C.Obj
  ε : C.Hom (X.obj 0) augObj
  aug_eq : C.comp ε (X.d 0 ⟨0, by omega⟩) = C.comp ε (X.d 0 ⟨1, by omega⟩)

/-- Pushing forward a simplicial object along a functor `F : C → D`. -/
def SimpObj.map {C D : Cat} (F : Func C D) (X : SimpObj C) : SimpObj D where
  obj := fun n => F.onObj (X.obj n)
  d := fun n i => F.onHom (X.d n i)
  s := fun n i => F.onHom (X.s n i)
  dd := fun n i j h => by rw [← F.onComp, X.dd n i j h, F.onComp]
  ss := fun n i j h => by rw [← F.onComp, X.ss n i j h, F.onComp]
  ds_lt := fun n i j h => by rw [← F.onComp, X.ds_lt n i j h, F.onComp]
  ds_eq := fun n i => by rw [← F.onComp, X.ds_eq n i, F.onId]
  ds_succ := fun n i => by rw [← F.onComp, X.ds_succ n i, F.onId]
  ds_gt := fun n i j h => by rw [← F.onComp, X.ds_gt n i j h, F.onComp]

/-- Pushing forward an augmented simplicial object along a functor `F : C → D`. -/
def AugSimpObj.map {C D : Cat} (F : Func C D) (A : AugSimpObj C) : AugSimpObj D where
  X := A.X.map F
  augObj := F.onObj A.augObj
  ε := F.onHom A.ε
  aug_eq := by dsimp only [SimpObj.map]; rw [← F.onComp, A.aug_eq, F.onComp]

/-- A cocone under a simplicial object `X` with vertex `Y`. -/
structure SimpCocone {C : Cat} (X : SimpObj C) (Y : C.Obj) where
  leg : ∀ n : Nat, C.Hom (X.obj n) Y
  comm_d : ∀ (n : Nat) (i : Fin (n + 2)), C.comp (leg n) (X.d n i) = leg (n + 1)
  comm_s : ∀ (n : Nat) (i : Fin (n + 1)), C.comp (leg (n + 1)) (X.s n i) = leg n

/-- Canonical leg `X_n → augObj` of an augmented simplicial object, defined inductively
    using `d_0`. -/
def AugSimpObj.leg {C : Cat} (A : AugSimpObj C) : ∀ n : Nat, C.Hom (A.X.obj n) A.augObj
  | 0 => A.ε
  | n + 1 => C.comp (A.leg n) (A.X.d n ⟨0, by omega⟩)

/-- An augmented simplicial object `A` exhibits `A.augObj` as the simplicial colimit of `A.X`. -/
def IsSimpColimit {C : Cat} (A : AugSimpObj C) : Prop :=
  ∀ (Y : C.Obj) (κ : SimpCocone A.X Y),
    ∃ u : C.Hom A.augObj Y,
      (∀ n : Nat, C.comp u (A.leg n) = κ.leg n) ∧
      (∀ u' : C.Hom A.augObj Y, (∀ n : Nat, C.comp u' (A.leg n) = κ.leg n) → u' = u)

/-- A splitting (extra degeneracy `s_{-1}`) of an augmented simplicial object `A`. -/
structure SplitAugSimp {C : Cat} (A : AugSimpObj C) where
  sExtraAug : C.Hom A.augObj (A.X.obj 0)
  sExtra : ∀ n : Nat, C.Hom (A.X.obj n) (A.X.obj (n + 1))
  eps_sExtraAug : C.comp A.ε sExtraAug = C.id A.augObj
  d0_sExtra : ∀ n : Nat, C.comp (A.X.d n ⟨0, by omega⟩) (sExtra n) = C.id (A.X.obj n)
  d1_sExtra0 : C.comp (A.X.d 0 ⟨1, by omega⟩) (sExtra 0) = C.comp sExtraAug A.ε
  d_succ_sExtra : ∀ (n : Nat) (i : Fin (n + 2)),
    C.comp (A.X.d (n + 1) ⟨i.val + 1, by omega⟩) (sExtra (n + 1)) =
      C.comp (sExtra n) (A.X.d n i)

/-! ## Section 2: Strict Monoidal Categories, Algebras, Left-Tensored & Bitensored Categories -/

/-- A strict monoidal category (presenting an associative monoidal structure, such as `End(C)`). -/
structure StrictMonCat where
  cat : Cat
  unit : cat.Obj
  tensorObj : cat.Obj → cat.Obj → cat.Obj
  tensorHom : ∀ {a1 a2 b1 b2 : cat.Obj},
    cat.Hom a1 a2 → cat.Hom b1 b2 → cat.Hom (tensorObj a1 b1) (tensorObj a2 b2)
  tensor_id : ∀ (a b : cat.Obj), tensorHom (cat.id a) (cat.id b) = cat.id (tensorObj a b)
  tensor_comp : ∀ {a1 a2 a3 b1 b2 b3 : cat.Obj}
    (f2 : cat.Hom a2 a3) (f1 : cat.Hom a1 a2) (g2 : cat.Hom b2 b3) (g1 : cat.Hom b1 b2),
    tensorHom (cat.comp f2 f1) (cat.comp g2 g1) =
      cat.comp (tensorHom f2 g2) (tensorHom f1 g1)
  tensor_assoc : ∀ a b c : cat.Obj, tensorObj (tensorObj a b) c = tensorObj a (tensorObj b c)
  unit_left : ∀ a : cat.Obj, tensorObj unit a = a
  unit_right : ∀ a : cat.Obj, tensorObj a unit = a
  tensorHom_assoc : ∀ {a1 a2 b1 b2 c1 c2 : cat.Obj}
    (f : cat.Hom a1 a2) (g : cat.Hom b1 b2) (h : cat.Hom c1 c2),
    HEq (tensorHom (tensorHom f g) h) (tensorHom f (tensorHom g h))
  tensorHom_unit_left : ∀ {a1 a2 : cat.Obj} (f : cat.Hom a1 a2),
    HEq (tensorHom (cat.id unit) f) f
  tensorHom_unit_right : ∀ {a1 a2 : cat.Obj} (f : cat.Hom a1 a2),
    HEq (tensorHom f (cat.id unit)) f

/-- Transport a morphism across object equalities in a category. -/
def Cat.eqToHom {C : Cat} {x y : C.Obj} (h : x = y) : C.Hom x y :=
  h ▸ C.id x

/-- The terminal strict monoidal category `*`. -/
def termMonCat : StrictMonCat where
  cat := {
    Obj := Unit
    Hom := fun _ _ => Unit
    id := fun _ => ()
    comp := fun _ _ => ()
    id_comp := fun _ => rfl
    comp_id := fun _ => rfl
    comp_assoc := fun _ _ _ => rfl
  }
  unit := ()
  tensorObj := fun _ _ => ()
  tensorHom := fun _ _ => ()
  tensor_id := fun _ _ => rfl
  tensor_comp := fun _ _ _ _ => rfl
  tensor_assoc := fun _ _ _ => rfl
  unit_left := fun _ => rfl
  unit_right := fun _ => rfl
  tensorHom_assoc := fun _ _ _ => HEq.rfl
  tensorHom_unit_left := fun _ => HEq.rfl
  tensorHom_unit_right := fun _ => HEq.rfl

/-- An associative algebra object `(T, η, μ)` in a strict monoidal category `A`. -/
structure AlgObj (A : StrictMonCat) where
  carrier : A.cat.Obj
  η : A.cat.Hom A.unit carrier
  μ : A.cat.Hom (A.tensorObj carrier carrier) carrier
  mul_assoc :
    A.cat.comp μ (A.tensorHom μ (A.cat.id carrier)) =
      A.cat.comp μ (A.cat.comp (A.tensorHom (A.cat.id carrier) μ)
        (Cat.eqToHom (A.tensor_assoc carrier carrier carrier)))
  unit_left :
    A.cat.comp μ (A.tensorHom η (A.cat.id carrier)) = Cat.eqToHom (A.unit_left carrier)
  unit_right :
    A.cat.comp μ (A.tensorHom (A.cat.id carrier) η) = Cat.eqToHom (A.unit_right carrier)

/-- The unique algebra object in the terminal strict monoidal category `*`. -/
def termAlg : AlgObj termMonCat where
  carrier := ()
  η := ()
  μ := ()
  mul_assoc := rfl
  unit_left := rfl
  unit_right := rfl

/-- A category left-tensored over a strict monoidal category `A` (presenting a coCartesian
    fibration over `LM^⊗` with algebra fiber `A` and module fiber `cat`). -/
structure LeftTensored (A : StrictMonCat) where
  cat : Cat
  actObj : A.cat.Obj → cat.Obj → cat.Obj
  actHom : ∀ {a1 a2 : A.cat.Obj} {m1 m2 : cat.Obj},
    A.cat.Hom a1 a2 → cat.Hom m1 m2 → cat.Hom (actObj a1 m1) (actObj a2 m2)
  act_id : ∀ (a : A.cat.Obj) (m : cat.Obj), actHom (A.cat.id a) (cat.id m) = cat.id (actObj a m)
  act_comp : ∀ {a1 a2 a3 : A.cat.Obj} {m1 m2 m3 : cat.Obj}
    (f2 : A.cat.Hom a2 a3) (f1 : A.cat.Hom a1 a2) (g2 : cat.Hom m2 m3) (g1 : cat.Hom m1 m2),
    actHom (A.cat.comp f2 f1) (cat.comp g2 g1) =
      cat.comp (actHom f2 g2) (actHom f1 g1)
  act_assoc : ∀ (a b : A.cat.Obj) (m : cat.Obj),
    actObj (A.tensorObj a b) m = actObj a (actObj b m)
  act_unit : ∀ m : cat.Obj, actObj A.unit m = m
  actHom_assoc : ∀ {a1 a2 b1 b2 : A.cat.Obj} {m1 m2 : cat.Obj}
    (f : A.cat.Hom a1 a2) (g : A.cat.Hom b1 b2) (h : cat.Hom m1 m2),
    HEq (actHom (A.tensorHom f g) h) (actHom f (actHom g h))
  actHom_unit : ∀ {m1 m2 : cat.Obj} (h : cat.Hom m1 m2),
    HEq (actHom (A.cat.id A.unit) h) h

/-- A category bitensored over `(A, B)` (presenting a coCartesian fibration over `BM^⊗` with
    left algebra fiber `A`, right algebra fiber `B`, and bimodule fiber `left.cat`). -/
structure Bitensored (A B : StrictMonCat) where
  left : LeftTensored A
  ractObj : left.cat.Obj → B.cat.Obj → left.cat.Obj
  ractHom : ∀ {m1 m2 : left.cat.Obj} {b1 b2 : B.cat.Obj},
    left.cat.Hom m1 m2 → B.cat.Hom b1 b2 → left.cat.Hom (ractObj m1 b1) (ractObj m2 b2)
  ract_id : ∀ (m : left.cat.Obj) (b : B.cat.Obj),
    ractHom (left.cat.id m) (B.cat.id b) = left.cat.id (ractObj m b)
  ract_comp : ∀ {m1 m2 m3 : left.cat.Obj} {b1 b2 b3 : B.cat.Obj}
    (f2 : left.cat.Hom m2 m3) (f1 : left.cat.Hom m1 m2)
    (g2 : B.cat.Hom b2 b3) (g1 : B.cat.Hom b1 b2),
    ractHom (left.cat.comp f2 f1) (B.cat.comp g2 g1) =
      left.cat.comp (ractHom f2 g2) (ractHom f1 g1)
  ract_assoc : ∀ (m : left.cat.Obj) (b c : B.cat.Obj),
    ractObj (ractObj m b) c = ractObj m (B.tensorObj b c)
  ract_unit : ∀ m : left.cat.Obj, ractObj m B.unit = m
  mid_assoc : ∀ (a : A.cat.Obj) (m : left.cat.Obj) (b : B.cat.Obj),
    ractObj (left.actObj a m) b = left.actObj a (ractObj m b)
  ractHom_assoc : ∀ {m1 m2 : left.cat.Obj} {b1 b2 c1 c2 : B.cat.Obj}
    (h : left.cat.Hom m1 m2) (f : B.cat.Hom b1 b2) (g : B.cat.Hom c1 c2),
    HEq (ractHom (ractHom h f) g) (ractHom h (B.tensorHom f g))
  ractHom_unit : ∀ {m1 m2 : left.cat.Obj} (h : left.cat.Hom m1 m2),
    HEq (ractHom h (B.cat.id B.unit)) h
  mid_assoc_hom : ∀ {a1 a2 : A.cat.Obj} {m1 m2 : left.cat.Obj} {b1 b2 : B.cat.Obj}
    (f : A.cat.Hom a1 a2) (h : left.cat.Hom m1 m2) (g : B.cat.Hom b1 b2),
    HEq (ractHom (left.actHom f h) g) (left.actHom f (ractHom h g))

/-- Canonical extension of a left-tensored category `L` (over `LM^⊗`) to a bitensored category
    (over `BM^⊗`) with trivial right action of `termMonCat = *` (Marc Hoyois's choice of `C^⊗`). -/
def leftToBitensored {A : StrictMonCat} (L : LeftTensored A) : Bitensored A termMonCat where
  left := L
  ractObj := fun m _ => m
  ractHom := fun h _ => h
  ract_id := fun _ _ => rfl
  ract_comp := fun _ _ _ _ => rfl
  ract_assoc := fun _ _ _ => rfl
  ract_unit := fun _ => rfl
  mid_assoc := fun _ _ _ => rfl
  ractHom_assoc := fun _ _ _ => HEq.rfl
  ractHom_unit := fun _ => HEq.rfl
  mid_assoc_hom := fun _ _ _ => HEq.rfl

/-- Canonical bitensored structure of a strict monoidal category `A` over `(A, A)`. -/
def selfBitensored (A : StrictMonCat) : Bitensored A A where
  left := {
    cat := A.cat
    actObj := A.tensorObj
    actHom := A.tensorHom
    act_id := A.tensor_id
    act_comp := A.tensor_comp
    act_assoc := A.tensor_assoc
    act_unit := A.unit_left
    actHom_assoc := A.tensorHom_assoc
    actHom_unit := A.tensorHom_unit_left
  }
  ractObj := A.tensorObj
  ractHom := A.tensorHom
  ract_id := A.tensor_id
  ract_comp := A.tensor_comp
  ract_assoc := A.tensor_assoc
  ract_unit := A.unit_right
  mid_assoc := A.tensor_assoc
  ractHom_assoc := A.tensorHom_assoc
  ractHom_unit := A.tensorHom_unit_right
  mid_assoc_hom := A.tensorHom_assoc

/-! ## Section 3: Left Modules `LMod_T(L)` and Bimodules `BMod_{T,S}(B)` -/

/-- A left `T`-module in a left-tensored category `L`. -/
structure LModObj {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) where
  carrier : L.cat.Obj
  act : L.cat.Hom (L.actObj T.carrier carrier) carrier
  act_assoc :
    L.cat.comp act (L.actHom T.μ (L.cat.id carrier)) =
      L.cat.comp act (L.cat.comp (L.actHom (A.cat.id T.carrier) act)
        (Cat.eqToHom (L.act_assoc T.carrier T.carrier carrier)))
  act_unit :
    L.cat.comp act (L.actHom T.η (L.cat.id carrier)) = Cat.eqToHom (L.act_unit carrier)

/-- A homomorphism of left `T`-modules. -/
structure LModHom {A : StrictMonCat} {L : LeftTensored A} {T : AlgObj A}
    (M N : LModObj L T) where
  hom : L.cat.Hom M.carrier N.carrier
  comm : L.cat.comp hom M.act = L.cat.comp N.act (L.actHom (A.cat.id T.carrier) hom)

/-- The category `LMod_T(L)` of left `T`-modules in `L`. -/
def LModCat {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) : Cat where
  Obj := LModObj L T
  Hom := LModHom
  id := fun M => {
    hom := L.cat.id M.carrier
    comm := by rw [L.act_id, L.cat.id_comp, L.cat.comp_id]
  }
  comp := fun g f => {
    hom := L.cat.comp g.hom f.hom
    comm := by
      rw [← L.cat.comp_assoc, f.comm, L.cat.comp_assoc, g.comm, ← L.cat.comp_assoc,
        ← L.act_comp, A.cat.id_comp]
  }
  id_comp := fun f => by cases f; dsimp only; congr 1; exact L.cat.id_comp _
  comp_id := fun f => by cases f; dsimp only; congr 1; exact L.cat.comp_id _
  comp_assoc := fun h g f => by
    cases h; cases g; cases f; dsimp only; congr 1; exact L.cat.comp_assoc _ _ _

/-- The forgetful functor `U : LMod_T(L) → L.cat`. -/
def forgetLMod {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) :
    Func (LModCat L T) L.cat where
  onObj := fun M => M.carrier
  onHom := fun f => f.hom
  onId := fun _ => rfl
  onComp := fun _ _ => rfl

/-- A `(T, S)`-bimodule in a bitensored category `B`. -/
structure BModObj {A R : StrictMonCat} (B : Bitensored A R) (T : AlgObj A) (S : AlgObj R) where
  lmod : LModObj B.left T
  ract : B.left.cat.Hom (B.ractObj lmod.carrier S.carrier) lmod.carrier
  ract_assoc :
    B.left.cat.comp ract (B.ractHom (B.left.cat.id lmod.carrier) S.μ) =
      B.left.cat.comp ract (B.left.cat.comp (B.ractHom ract (R.cat.id S.carrier))
        (Cat.eqToHom (B.ract_assoc lmod.carrier S.carrier S.carrier).symm))
  ract_unit :
    B.left.cat.comp ract (B.ractHom (B.left.cat.id lmod.carrier) S.η) =
      Cat.eqToHom (B.ract_unit lmod.carrier)
  bimod_compat :
    B.left.cat.comp ract (B.ractHom lmod.act (R.cat.id S.carrier)) =
      B.left.cat.comp lmod.act (B.left.cat.comp (B.left.actHom (A.cat.id T.carrier) ract)
        (Cat.eqToHom (B.mid_assoc T.carrier lmod.carrier S.carrier)))

/-- A homomorphism of `(T, S)`-bimodules. -/
structure BModHom {A R : StrictMonCat} {B : Bitensored A R} {T : AlgObj A} {S : AlgObj R}
    (M N : BModObj B T S) where
  lhom : LModHom M.lmod N.lmod
  rcomm : B.left.cat.comp lhom.hom M.ract =
    B.left.cat.comp N.ract (B.ractHom lhom.hom (R.cat.id S.carrier))

/-- The category `BMod_{T, S}(B)` of `(T, S)`-bimodules in `B`. -/
def BModCat {A R : StrictMonCat} (B : Bitensored A R) (T : AlgObj A) (S : AlgObj R) : Cat where
  Obj := BModObj B T S
  Hom := BModHom
  id := fun M => {
    lhom := (LModCat B.left T).id M.lmod
    rcomm := by dsimp only [LModCat]; rw [B.ract_id, B.left.cat.id_comp, B.left.cat.comp_id]
  }
  comp := fun g f => {
    lhom := (LModCat B.left T).comp g.lhom f.lhom
    rcomm := by
      dsimp only [LModCat]
      rw [← B.left.cat.comp_assoc, f.rcomm, B.left.cat.comp_assoc, g.rcomm,
        ← B.left.cat.comp_assoc, ← B.ract_comp, R.cat.id_comp]
  }
  id_comp := fun f => by
    cases f with | mk lh rc =>
    dsimp only; congr 1; exact (LModCat B.left T).id_comp lh
  comp_id := fun f => by
    cases f with | mk lh rc =>
    dsimp only; congr 1; exact (LModCat B.left T).comp_id lh
  comp_assoc := fun h g f => by
    cases h with | mk lh _ => cases g with | mk lg _ => cases f with | mk lf _ =>
    dsimp only; congr 1; exact (LModCat B.left T).comp_assoc lh lg lf

/-- The forgetful functor `BMod_{T, S}(B) → B.left.cat`. -/
def forgetBMod {A R : StrictMonCat} (B : Bitensored A R) (T : AlgObj A) (S : AlgObj R) :
    Func (BModCat B T S) B.left.cat where
  onObj := fun M => M.lmod.carrier
  onHom := fun f => f.lhom.hom
  onId := fun _ => rfl
  onComp := fun _ _ => rfl

/-- The algebra `T` viewed as a `(T, T)`-bimodule in `selfBitensored A`
    (the "bimodule instance of `T`" in `Bar_T(T, M)_•`). -/
def selfBimod (A : StrictMonCat) (T : AlgObj A) : BModObj (selfBitensored A) T T where
  lmod := {
    carrier := T.carrier
    act := T.μ
    act_assoc := T.mul_assoc
    act_unit := T.unit_left
  }
  ract := T.μ
  ract_assoc := by
    dsimp only [selfBitensored]
    have hsymm : ∀ {x y : A.cat.Obj} (p : x = y),
        A.cat.comp (Cat.eqToHom p) (Cat.eqToHom p.symm) = A.cat.id y := by
      intro x y p; cases p; exact A.cat.id_comp _
    have hmul := congrArg
      (fun u => A.cat.comp u (Cat.eqToHom (A.tensor_assoc T.carrier T.carrier T.carrier).symm))
      T.mul_assoc.symm
    rw [← A.cat.comp_assoc, ← A.cat.comp_assoc, hsymm, A.cat.comp_id, ← A.cat.comp_assoc] at hmul
    exact hmul
  ract_unit := T.unit_right
  bimod_compat := T.mul_assoc

/-! ## Section 4: Operadic Retraction `f` (HA Example 4.4.2.12) & Two-Sided Bar Construction -/

/-- The 3 colors of the bimodule operad `BM^⊗`: left algebra `aL`, bimodule `m`, right algebra `aR`. -/
inductive BMColor : Type where
  | aL : BMColor
  | m : BMColor
  | aR : BMColor
deriving DecidableEq

/-- Generalized active profiles `(c_1, ..., c_k) → c` in `BM^⊗` (allowing a nonempty contiguous
    block of `m`-colors between `aL`-colors and `aR`-colors, which contract to `m` in the
    relative tensor product of HA Example 4.4.2.12). -/
def BMActive : List BMColor → BMColor → Prop
  | cs, BMColor.aL => ∀ c ∈ cs, c = BMColor.aL
  | cs, BMColor.aR => ∀ c ∈ cs, c = BMColor.aR
  | cs, BMColor.m => ∃ pre mid post : List BMColor,
      cs = pre ++ mid ++ post ∧
      mid ≠ [] ∧
      (∀ c ∈ pre, c = BMColor.aL) ∧
      (∀ c ∈ mid, c = BMColor.m) ∧
      (∀ c ∈ post, c = BMColor.aR)

/-- The 5 colors of the two-sided bar operad `B_2^⊗` (HA Construction 4.4.2.7):
    three algebra colors `a0, a1, a2` and two bimodule colors `m01, m12`. -/
inductive BarColor : Type where
  | a0 : BarColor
  | m01 : BarColor
  | a1 : BarColor
  | m12 : BarColor
  | a2 : BarColor
deriving DecidableEq

/-- Active multimorphisms `(c_1, ..., c_k) → c` in the two-sided bar operad `B_2^⊗`. -/
def BarActive : List BarColor → BarColor → Prop
  | cs, BarColor.a0 => ∀ c ∈ cs, c = BarColor.a0
  | cs, BarColor.a1 => cs ≠ [] ∧ ∀ c ∈ cs, c = BarColor.a1
  | cs, BarColor.a2 => ∀ c ∈ cs, c = BarColor.a2
  | cs, BarColor.m01 => ∃ pre post : List BarColor,
      cs = pre ++ [BarColor.m01] ++ post ∧
      (∀ c ∈ pre, c = BarColor.a0) ∧
      (∀ c ∈ post, c = BarColor.a1)
  | cs, BarColor.m12 => ∃ pre post : List BarColor,
      cs = pre ++ [BarColor.m12] ++ post ∧
      (∀ c ∈ pre, c = BarColor.a1) ∧
      (∀ c ∈ post, c = BarColor.a2)

/-- The active `(n + 2)`-ary bar profile `[m01, a1, ..., a1, m12]` (with `n` copies of `a1`)
    generating the `n`-simplex `P ⊗ A_1^{⊗ n} ⊗ Q` of the two-sided bar construction. -/
def barProfile (n : Nat) : List BarColor :=
  [BarColor.m01] ++ List.replicate n BarColor.a1 ++ [BarColor.m12]

/-- The operadic retraction `f : B_2^⊗ → BM^⊗` of HA Example 4.4.2.12:
    preserves outer algebra colors `a0 ↦ aL`, `a2 ↦ aR` and collapses `m01, a1, m12`
    into the bimodule color `m` (so the bar construction retains outer `(A_0, A_2)`-bimodule
    structure, hence lands in `BMod_{T, *}(C) ≅ LMod_T(C)`). -/
def fRetract : BarColor → BMColor
  | BarColor.a0 => BMColor.aL
  | BarColor.m01 => BMColor.m
  | BarColor.a1 => BMColor.m
  | BarColor.m12 => BMColor.m
  | BarColor.a2 => BMColor.aR

/-- The section `i : BM^⊗ → B_2^⊗` sending `aL ↦ a0`, `m ↦ m01`, `aR ↦ a2`. -/
def iSection : BMColor → BarColor
  | BMColor.aL => BarColor.a0
  | BMColor.m => BarColor.m01
  | BMColor.aR => BarColor.a2

/-- Iterated left action `T^{⊗ n} ▷ M` of an algebra `T` on an object `M` of `L`. -/
def iterAct {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) : Nat → L.cat.Obj → L.cat.Obj
  | 0, m => m
  | n + 1, m => L.actObj T.carrier (iterAct L T n m)

/-- The free left `T`-module `T ▷ X` on an object `X` of `L.cat`. -/
def freeLMod {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (X : L.cat.Obj) :
    LModObj L T where
  carrier := L.actObj T.carrier X
  act := L.cat.comp (L.actHom T.μ (L.cat.id X)) (Cat.eqToHom (L.act_assoc T.carrier T.carrier X).symm)
  act_assoc := by
    have cat_eqToHom_trans : ∀ {a b c : L.cat.Obj} (h1 : a = b) (h2 : b = c),
        L.cat.comp (Cat.eqToHom h2) (Cat.eqToHom h1) = Cat.eqToHom (h1.trans h2) := by
      intro a b c h1 h2; cases h1; cases h2; exact L.cat.id_comp _
    have cat_heq_to_eqToHom : ∀ {a1 a2 b1 b2 : L.cat.Obj}
        {f : L.cat.Hom a1 b1} {g : L.cat.Hom a2 b2} (h1 : a1 = a2) (h2 : b1 = b2), HEq f g →
        L.cat.comp (Cat.eqToHom h2) f = L.cat.comp g (Cat.eqToHom h1) := by
      intro a1 a2 b1 b2 f g h1 h2 h; cases h1; cases h2; cases eq_of_heq h
      dsimp only [Cat.eqToHom]; rw [L.cat.id_comp, L.cat.comp_id]
    have actHom_eqToHom_left : ∀ {a1 a2 : A.cat.Obj} (h : a1 = a2) (Y : L.cat.Obj),
        L.actHom (Cat.eqToHom h) (L.cat.id Y) = Cat.eqToHom (congrArg (fun a => L.actObj a Y) h) := by
      intro a1 a2 h Y; cases h; exact L.act_id _ _
    have actHom_eqToHom_right : ∀ (a : A.cat.Obj) {x1 x2 : L.cat.Obj} (h : x1 = x2),
        L.actHom (A.cat.id a) (Cat.eqToHom h) = Cat.eqToHom (congrArg (L.actObj a) h) := by
      intro a x1 x2 h; cases h; exact L.act_id _ _
    have ha := congrArg (fun u => L.actHom u (L.cat.id X)) T.mul_assoc
    have h1 : L.actHom (A.cat.comp T.μ (A.tensorHom T.μ (A.cat.id T.carrier))) (L.cat.id X) =
        L.cat.comp (L.actHom T.μ (L.cat.id X))
          (L.actHom (A.tensorHom T.μ (A.cat.id T.carrier)) (L.cat.id X)) := by
      rw [← L.act_comp, L.cat.id_comp]
    have h2 : L.actHom (A.cat.comp T.μ (A.cat.comp (A.tensorHom (A.cat.id T.carrier) T.μ)
          (Cat.eqToHom (A.tensor_assoc T.carrier T.carrier T.carrier)))) (L.cat.id X) =
        L.cat.comp (L.actHom T.μ (L.cat.id X))
          (L.cat.comp (L.actHom (A.tensorHom (A.cat.id T.carrier) T.μ) (L.cat.id X))
            (L.actHom (Cat.eqToHom (A.tensor_assoc T.carrier T.carrier T.carrier)) (L.cat.id X))) := by
      rw [← L.act_comp, ← L.act_comp, L.cat.id_comp, L.cat.id_comp]
    rw [h1, h2] at ha
    have hstep := congrArg
      (fun u => L.cat.comp u (Cat.eqToHom (L.act_assoc (A.tensorObj T.carrier T.carrier) T.carrier X).symm)) ha
    have hconj1 :
        L.cat.comp (L.actHom (A.tensorHom T.μ (A.cat.id T.carrier)) (L.cat.id X))
          (Cat.eqToHom (L.act_assoc (A.tensorObj T.carrier T.carrier) T.carrier X).symm) =
        L.cat.comp (Cat.eqToHom (L.act_assoc T.carrier T.carrier X).symm)
          (L.actHom T.μ (L.cat.id (L.actObj T.carrier X))) := by
      have hheq := L.actHom_assoc T.μ (A.cat.id T.carrier) (L.cat.id X)
      rw [L.act_id] at hheq
      exact (cat_heq_to_eqToHom
        (L.act_assoc (A.tensorObj T.carrier T.carrier) T.carrier X).symm
        (L.act_assoc T.carrier T.carrier X).symm hheq.symm).symm
    have hconj2 :
        L.cat.comp (L.actHom (A.tensorHom (A.cat.id T.carrier) T.μ) (L.cat.id X))
          (L.cat.comp (L.actHom (Cat.eqToHom (A.tensor_assoc T.carrier T.carrier T.carrier)) (L.cat.id X))
            (Cat.eqToHom (L.act_assoc (A.tensorObj T.carrier T.carrier) T.carrier X).symm)) =
        L.cat.comp (Cat.eqToHom (L.act_assoc T.carrier T.carrier X).symm)
          (L.cat.comp (L.actHom (A.cat.id T.carrier)
            (L.cat.comp (L.actHom T.μ (L.cat.id X)) (Cat.eqToHom (L.act_assoc T.carrier T.carrier X).symm)))
            (Cat.eqToHom (L.act_assoc T.carrier T.carrier (L.actObj T.carrier X)))) := by
      rw [actHom_eqToHom_left, cat_eqToHom_trans]
      have hsplit : L.actHom (A.cat.id T.carrier)
          (L.cat.comp (L.actHom T.μ (L.cat.id X)) (Cat.eqToHom (L.act_assoc T.carrier T.carrier X).symm)) =
          L.cat.comp (L.actHom (A.cat.id T.carrier) (L.actHom T.μ (L.cat.id X)))
            (L.actHom (A.cat.id T.carrier) (Cat.eqToHom (L.act_assoc T.carrier T.carrier X).symm)) := by
        rw [← L.act_comp, A.cat.id_comp]
      rw [hsplit, actHom_eqToHom_right, ← L.cat.comp_assoc, cat_eqToHom_trans]
      have hheq := L.actHom_assoc (A.cat.id T.carrier) T.μ (L.cat.id X)
      have hsand : ∀ {a1 a2 a3 b1 b2 : L.cat.Obj} {f : L.cat.Hom a1 b1} {g : L.cat.Hom a2 b2},
          HEq f g → ∀ (h1 : a3 = a1) (h2 : b2 = b1) (h3 : a3 = a2),
          L.cat.comp f (Cat.eqToHom h1) = L.cat.comp (Cat.eqToHom h2) (L.cat.comp g (Cat.eqToHom h3)) := by
        intro a1 a2 a3 b1 b2 f g h h1 h2 h3
        cases h1; cases h2; cases h3; cases eq_of_heq h
        dsimp only [Cat.eqToHom]; rw [L.cat.id_comp, L.cat.comp_id]
      exact hsand hheq _ _ _
    rw [← L.cat.comp_assoc, hconj1, L.cat.comp_assoc] at hstep
    have hrhs :
        L.cat.comp (L.cat.comp (L.actHom T.μ (L.cat.id X))
          (L.cat.comp (L.actHom (A.tensorHom (A.cat.id T.carrier) T.μ) (L.cat.id X))
            (L.actHom (Cat.eqToHom (A.tensor_assoc T.carrier T.carrier T.carrier)) (L.cat.id X))))
          (Cat.eqToHom (L.act_assoc (A.tensorObj T.carrier T.carrier) T.carrier X).symm) =
        L.cat.comp (L.cat.comp (L.actHom T.μ (L.cat.id X))
          (Cat.eqToHom (L.act_assoc T.carrier T.carrier X).symm))
          (L.cat.comp (L.actHom (A.cat.id T.carrier)
            (L.cat.comp (L.actHom T.μ (L.cat.id X)) (Cat.eqToHom (L.act_assoc T.carrier T.carrier X).symm)))
            (Cat.eqToHom (L.act_assoc T.carrier T.carrier (L.actObj T.carrier X)))) := by
      rw [← L.cat.comp_assoc (L.actHom T.μ (L.cat.id X)),
          ← L.cat.comp_assoc (L.actHom (A.tensorHom (A.cat.id T.carrier) T.μ) (L.cat.id X)),
          hconj2, L.cat.comp_assoc]
    rw [hrhs] at hstep
    exact hstep
  act_unit := by
    have cat_eqToHom_trans : ∀ {a b c : L.cat.Obj} (h1 : a = b) (h2 : b = c),
        L.cat.comp (Cat.eqToHom h2) (Cat.eqToHom h1) = Cat.eqToHom (h1.trans h2) := by
      intro a b c h1 h2; cases h1; cases h2; exact L.cat.id_comp _
    have cat_heq_to_eqToHom : ∀ {a1 a2 b1 b2 : L.cat.Obj}
        {f : L.cat.Hom a1 b1} {g : L.cat.Hom a2 b2} (h1 : a1 = a2) (h2 : b1 = b2), HEq f g →
        L.cat.comp (Cat.eqToHom h2) f = L.cat.comp g (Cat.eqToHom h1) := by
      intro a1 a2 b1 b2 f g h1 h2 h; cases h1; cases h2; cases eq_of_heq h
      dsimp only [Cat.eqToHom]; rw [L.cat.id_comp, L.cat.comp_id]
    have actHom_eqToHom_left : ∀ {a1 a2 : A.cat.Obj} (h : a1 = a2) (Y : L.cat.Obj),
        L.actHom (Cat.eqToHom h) (L.cat.id Y) = Cat.eqToHom (congrArg (fun a => L.actObj a Y) h) := by
      intro a1 a2 h Y; cases h; exact L.act_id _ _
    have ha := congrArg (fun u => L.actHom u (L.cat.id X)) T.unit_left
    have h1 : L.actHom (A.cat.comp T.μ (A.tensorHom T.η (A.cat.id T.carrier))) (L.cat.id X) =
        L.cat.comp (L.actHom T.μ (L.cat.id X))
          (L.actHom (A.tensorHom T.η (A.cat.id T.carrier)) (L.cat.id X)) := by
      rw [← L.act_comp, L.cat.id_comp]
    rw [h1] at ha
    have hstep := congrArg
      (fun u => L.cat.comp u (Cat.eqToHom (L.act_assoc A.unit T.carrier X).symm)) ha
    have hconj :
        L.cat.comp (L.actHom (A.tensorHom T.η (A.cat.id T.carrier)) (L.cat.id X))
          (Cat.eqToHom (L.act_assoc A.unit T.carrier X).symm) =
        L.cat.comp (Cat.eqToHom (L.act_assoc T.carrier T.carrier X).symm)
          (L.actHom T.η (L.cat.id (L.actObj T.carrier X))) := by
      have hheq := L.actHom_assoc T.η (A.cat.id T.carrier) (L.cat.id X)
      rw [L.act_id] at hheq
      exact (cat_heq_to_eqToHom
        (L.act_assoc A.unit T.carrier X).symm
        (L.act_assoc T.carrier T.carrier X).symm hheq.symm).symm
    rw [← L.cat.comp_assoc, hconj, L.cat.comp_assoc, actHom_eqToHom_left, cat_eqToHom_trans] at hstep
    exact hstep
/-! ## Section 5: Strict Monoidal Category of Endofunctors `End(C)` -/

/-- A natural transformation between parallel functors `F, G : C → D`. -/
structure NatTrans {C D : Cat} (F G : Func C D) where
  app : ∀ x : C.Obj, D.Hom (F.onObj x) (G.onObj x)
  nat : ∀ {x y : C.Obj} (f : C.Hom x y),
    D.comp (app y) (F.onHom f) = D.comp (G.onHom f) (app x)

/-- The strict monoidal category `End(C)` of endofunctors and natural transformations on `C`. -/
def endMonCat (C : Cat) : StrictMonCat where
  cat := {
    Obj := Func C C
    Hom := NatTrans
    id := fun F => {
      app := fun x => C.id (F.onObj x)
      nat := fun f => by rw [C.id_comp, C.comp_id]
    }
    comp := fun β α => {
      app := fun x => C.comp (β.app x) (α.app x)
      nat := fun f => by rw [← C.comp_assoc, α.nat, C.comp_assoc, β.nat, ← C.comp_assoc]
    }
    id_comp := fun α => by cases α; dsimp only; congr 1; funext x; exact C.id_comp _
    comp_id := fun α => by cases α; dsimp only; congr 1; funext x; exact C.comp_id _
    comp_assoc := fun γ β α => by
      cases γ; cases β; cases α; dsimp only; congr 1; funext x; exact C.comp_assoc _ _ _
  }
  unit := Func.id C
  tensorObj := fun F G => Func.comp F G
  tensorHom := fun {F1 F2 G1 G2} α β => {
    app := fun x => C.comp (α.app (G2.onObj x)) (F1.onHom (β.app x))
    nat := fun {x y} f => by
      dsimp only [Func.comp]
      rw [← C.comp_assoc, ← F1.onComp, β.nat, F1.onComp, C.comp_assoc, α.nat, ← C.comp_assoc]
  }
  tensor_id := fun F G => by
    congr 1; funext x; dsimp only [Func.comp]; rw [F.onId, C.id_comp]
  tensor_comp := fun {F1 F2 F3 G1 G2 G3} α2 α1 β2 β1 => by
    congr 1; funext x; dsimp only [Func.comp]
    rw [F1.onComp, C.comp_assoc, ← C.comp_assoc (α2.app (G3.onObj x)), α1.nat (β2.app x),
      C.comp_assoc, ← C.comp_assoc (C.comp (α2.app (G3.onObj x)) (F2.onHom (β2.app x)))]
  tensor_assoc := fun F G H => by cases F; cases G; cases H; rfl
  unit_left := fun F => by cases F; rfl
  unit_right := fun F => by cases F; rfl
  tensorHom_assoc := fun {F1 F2 G1 G2 H1 H2} α β γ => by
    cases F1 with | mk _ _ _ F1c =>
    cases F2; cases G1; cases G2; cases H1; cases H2
    apply heq_of_eq; congr 1; funext x
    dsimp only [Func.comp]
    rw [← C.comp_assoc]
    congr 1; exact (F1c _ _).symm
  tensorHom_unit_left := fun {F1 F2} α => by
    cases F1; cases F2
    apply heq_of_eq; congr 1; funext x
    dsimp only [Func.id, Func.comp]; exact C.id_comp _
  tensorHom_unit_right := fun {F1 F2} α => by
    cases F1 with | mk _ _ F1id _ =>
    cases F2
    apply heq_of_eq; congr 1; funext x
    dsimp only [Func.id, Func.comp]; rw [F1id, C.comp_id]

/-- Canonical left-tensored action of `End(C)` on `C` by evaluation `(F, x) ↦ F(x)`. -/
def endLeftTensored (C : Cat) : LeftTensored (endMonCat C) where
  cat := C
  actObj := fun F x => F.onObj x
  actHom := fun {F1 F2 x1 x2} α f => C.comp (α.app x2) (F1.onHom f)
  act_id := fun F x => by dsimp only [endMonCat]; rw [F.onId, C.id_comp]
  act_comp := fun {F1 F2 F3 x1 x2 x3} α2 α1 f2 f1 => by
    dsimp only [endMonCat]
    rw [F1.onComp, C.comp_assoc, ← C.comp_assoc (α2.app x3), α1.nat f2,
      C.comp_assoc, ← C.comp_assoc (C.comp (α2.app x3) (F2.onHom f2))]
  act_assoc := fun _ _ _ => rfl
  act_unit := fun _ => rfl
  actHom_assoc := fun {F1 F2 G1 G2 x1 x2} α β f => by
    dsimp only [endMonCat, Func.comp]
    apply heq_of_eq
    rw [F1.onComp, C.comp_assoc]
  actHom_unit := fun {x1 x2} f => by
    dsimp only [endMonCat, Func.id]
    apply heq_of_eq
    exact C.id_comp f

/-! ## Main Theorem (MO 290035) -/

/--
**Main Theorem (MO 290035 — Bar Construction in the Barr–Beck Theorem)**:

1. **Choice of `C^⊗` (`BM^⊗`-extension)**: For any left-tensored category `L` over a strict
   monoidal category `A` and any algebra `T : AlgObj A`, endowing `L` with the trivial right
   action of `* = termMonCat` (`leftToBitensored L`) gives a canonical isomorphism of categories
   `BMod_{T, *}(leftToBitensored L) ≅ LMod_T(L)` commuting with the forgetful functors to `L.cat`.

2. **Choice of `f` (HA Example 4.4.2.12) & `F_0 = (T, M)`**:
   - The operadic map `fRetract : BarColor → BMColor` is a retraction of `iSection` (`fRetract ∘ iSection = id`)
     that preserves outer algebra colors (`a0 ↦ aL`, `a2 ↦ aR`), preserves active multimorphisms,
     and maps every `n`-ary bar profile `barProfile n` to a list of `n + 2` copies of `m`.
   - For every `L : LeftTensored A`, `T : AlgObj A`, and `M : LModObj L T`, the `(T, T)`-bimodule
     instance `selfBimod A T` and `(T, *)`-bimodule `M` determine an augmented simplicial object
     `B : AugSimpObj (LModCat L T)` **strictly inside `LMod_T(L)`** whose `n`-simplex is the free
     left `T`-module `freeLMod L T (iterAct L T n M.carrier)` (carrier `T^{⊗ (n+1)} ▷ M`),
     with augmentation `ε.hom = M.act` and `B.augObj = M`.

3. **Splitting & Barr–Beck Colimit (HA Lemma 4.7.3.13)**:
   - For the bar resolution `B` of (2), the underlying augmented simplicial object
     `B.map (forgetLMod L T)` in `L.cat` admits a splitting (`SplitAugSimp`), hence is an
     absolute simplicial colimit (`IsSimpColimit` preserved by every functor `F : Func L.cat D`).
   - Moreover, `B` itself is a simplicial colimit (`IsSimpColimit B`) in `LModCat L T`,
     resolving every left `T`-module `M` as the canonical colimit of free `T`-modules.

4. **Endomorphism Monad Instantiation (`A = End(C)`)**:
   For any small category `C`, any monad `T : AlgObj (endMonCat C)`, and any Eilenberg–Moore
   `T`-algebra `M : LModObj (endLeftTensored C) T`, the construction yields an augmented simplicial
   object `B : AugSimpObj (LModCat (endLeftTensored C) T)` with `B.augObj = M`, level-`n` free
   algebra `freeLMod (endLeftTensored C) T (iterAct (endLeftTensored C) T n M.carrier)`, split
   underlying diagram in `C`, and colimit `M` in `LModCat (endLeftTensored C) T`.
-/
theorem main :
    -- (1) BM^⊗ extension with right algebra * identifies BMod_{T,*}(C) ≅ LMod_T(C)
    (∀ (A : StrictMonCat) (L : LeftTensored A) (T : AlgObj A),
      ∃ iso : CatIso (BModCat (leftToBitensored L) T termAlg) (LModCat L T),
        Func.comp (forgetLMod L T) iso.toFunc = forgetBMod (leftToBitensored L) T termAlg) ∧
    -- (2) Example 4.4.2.12 operadic retraction f
    ((∀ c : BMColor, fRetract (iSection c) = c) ∧
      (∀ (cs : List BarColor) (c : BarColor),
        BarActive cs c → BMActive (cs.map fRetract) (fRetract c)) ∧
      (∀ n : Nat, (barProfile n).map fRetract = List.replicate (n + 2) BMColor.m)) ∧
    -- (3) Two-sided bar construction Bar_T(T, M)_• in LMod_T(L), splitting in L.cat,
    --     absolute colimit under every functor, and colimit in LMod_T(L) (HA Lemma 4.7.3.13)
    (∀ (A : StrictMonCat) (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T),
      ∃ B : AugSimpObj (LModCat L T),
        B.augObj = M ∧
        (∀ n : Nat, B.X.obj n = freeLMod L T (iterAct L T n M.carrier) ∧
          (B.X.obj n).carrier = L.actObj (selfBimod A T).lmod.carrier (iterAct L T n M.carrier)) ∧
        HEq B.ε.hom M.act ∧
        Nonempty (SplitAugSimp (B.map (forgetLMod L T))) ∧
        (∀ (D : Cat) (F : Func L.cat D), IsSimpColimit ((B.map (forgetLMod L T)).map F)) ∧
        IsSimpColimit B) ∧
    -- (4) Instantiation to A = End(C) acting on C by evaluation
    (∀ (C : Cat) (T : AlgObj (endMonCat C)) (M : LModObj (endLeftTensored C) T),
      ∃ B : AugSimpObj (LModCat (endLeftTensored C) T),
        B.augObj = M ∧
        (∀ n : Nat, B.X.obj n = freeLMod (endLeftTensored C) T (iterAct (endLeftTensored C) T n M.carrier)) ∧
        Nonempty (SplitAugSimp (B.map (forgetLMod (endLeftTensored C) T))) ∧
        IsSimpColimit B) := by
  sorry

end OMA.S_mo_290035
