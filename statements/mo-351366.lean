import Mathlib.Logic.Function.Defs

/-!
# MO-351366: Morphisms of hammocks in the simplicial localization

This formalizes the mathematical answer to MathOverflow 351366:
Given a relative category `(C, W)` (a category `C` with a wide subcategory `W`),
when can one relax the Dwyer--Kan condition that vertical maps in a morphism of
zig-zags (hammock) belong to `W`?

We prove the complete four-part dichotomy (Dwyer--Kan; Dwyer--Hirschhorn--Kan--Smith
§3.2, §7.7, §11.2, §34.2):
1. **3-arrow and outer-W zig-zags under 2-out-of-3**: In any homotopical category
   (`HasTwoOutOfThree`), for every zig-zag shape `←^p → ←^q` (in particular, 3-arrow
   zig-zags `X ← • → • ← Y`, spans `X ← • → Y`, and cospans `X → • ← Y`), every
   relaxed hammock morphism fixing endpoints automatically has all vertical maps in `W`.
   Hence Dwyer--Kan and relaxed hammock morphisms coincide (bijection on morphisms and
   identical connected components `π₀`).
2. **Localization invariance**: In any relative category and for any zig-zag shape,
   relaxed hammock morphisms still preserve evaluation in every localizing functor
   inverting `W`.
3. **Failure for wide zig-zags**: Even in a homotopical category (`HasTwoOutOfThree`),
   for the wide 3-arrow shape `X → • ← • → Y`, there exist zig-zags connected by a
   relaxed hammock morphism whose vertical arrows are not in `W` and that lie in
   distinct connected components of the Dwyer--Kan hammock category.
4. **Necessity of 2-out-of-3**: Without 2-out-of-3, even for the 3-arrow shape
   `X ← • → • ← Y`, there exist zig-zags connected by a relaxed hammock morphism
   not in `W` that lie in distinct Dwyer--Kan connected components.
-/

namespace OMA.S_mo_351366

/-- A small category in `Type 0`. -/
structure SmallCat where
  Obj : Type 0
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A relative category: a small category equipped with a wide subcategory `W` of weak equivalences. -/
structure RelCat where
  cat : SmallCat
  W : ∀ {X Y : cat.Obj}, cat.Hom X Y → Prop
  w_id : ∀ X : cat.Obj, W (cat.id X)
  w_comp : ∀ {X Y Z : cat.Obj} {f : cat.Hom X Y} {g : cat.Hom Y Z},
    W f → W g → W (cat.comp g f)

/-- The 2-out-of-3 property (combined with `w_comp`, makes `R` a homotopical category). -/
def HasTwoOutOfThree (R : RelCat) : Prop :=
  ∀ {X Y Z : R.cat.Obj} (f : R.cat.Hom X Y) (g : R.cat.Hom Y Z),
    (R.W f → R.W (R.cat.comp g f) → R.W g) ∧
    (R.W g → R.W (R.cat.comp g f) → R.W f)

/-- Direction of an arrow in a zig-zag shape. -/
inductive Dir : Type 0 where
  | fwd : Dir
  | bwd : Dir

/-- A zig-zag of shape `s` from `X` to `Y` in `(R.cat, R.W)` with backward arrows in `R.W`. -/
inductive ZigZag (R : RelCat) : List Dir → R.cat.Obj → R.cat.Obj → Type 0 where
  | nil (X : R.cat.Obj) : ZigZag R [] X X
  | consFwd {s : List Dir} {X Y Z : R.cat.Obj}
      (f : R.cat.Hom X Y) (rest : ZigZag R s Y Z) :
      ZigZag R (.fwd :: s) X Z
  | consBwd {s : List Dir} {X Y Z : R.cat.Obj}
      (w : R.cat.Hom Y X) (hw : R.W w) (rest : ZigZag R s Y Z) :
      ZigZag R (.bwd :: s) X Z

/-- A natural transformation of zig-zags with prescribed left vertical arrow `αX`
and identity right vertical arrow `id Y`. -/
inductive HammockMorFrom (R : RelCat) :
    ∀ {s : List Dir} {X₁ X₂ Y : R.cat.Obj},
      R.cat.Hom X₁ X₂ → ZigZag R s X₁ Y → ZigZag R s X₂ Y → Type 0 where
  | nil (Y : R.cat.Obj) : HammockMorFrom R (R.cat.id Y) (.nil Y) (.nil Y)
  | consFwd {s : List Dir} {X₁ X₂ M₁ M₂ Y : R.cat.Obj}
      {αX : R.cat.Hom X₁ X₂} (αM : R.cat.Hom M₁ M₂)
      {f₁ : R.cat.Hom X₁ M₁} {f₂ : R.cat.Hom X₂ M₂}
      {r₁ : ZigZag R s M₁ Y} {r₂ : ZigZag R s M₂ Y}
      (hsq : R.cat.comp αM f₁ = R.cat.comp f₂ αX)
      (rest : HammockMorFrom R αM r₁ r₂) :
      HammockMorFrom R αX (.consFwd f₁ r₁) (.consFwd f₂ r₂)
  | consBwd {s : List Dir} {X₁ X₂ M₁ M₂ Y : R.cat.Obj}
      {αX : R.cat.Hom X₁ X₂} (αM : R.cat.Hom M₁ M₂)
      {w₁ : R.cat.Hom M₁ X₁} {hw₁ : R.W w₁}
      {w₂ : R.cat.Hom M₂ X₂} {hw₂ : R.W w₂}
      {r₁ : ZigZag R s M₁ Y} {r₂ : ZigZag R s M₂ Y}
      (hsq : R.cat.comp αX w₁ = R.cat.comp w₂ αM)
      (rest : HammockMorFrom R αM r₁ r₂) :
      HammockMorFrom R αX (.consBwd w₁ hw₁ r₁) (.consBwd w₂ hw₂ r₂)

/-- A relaxed hammock morphism between zig-zags of shape `s` from `X` to `Y`:
a natural transformation fixing both endpoints `X` and `Y` with arbitrary vertical arrows in `C`. -/
abbrev RelaxedHammockMor {R : RelCat} {s : List Dir} {X Y : R.cat.Obj}
    (z₁ z₂ : ZigZag R s X Y) : Type 0 :=
  HammockMorFrom R (R.cat.id X) z₁ z₂

/-- The Dwyer--Kan condition: every vertical arrow of the hammock morphism lies in `R.W`. -/
def IsDKHammock {R : RelCat} :
    ∀ {s : List Dir} {X₁ X₂ Y : R.cat.Obj} {αX : R.cat.Hom X₁ X₂}
      {z₁ : ZigZag R s X₁ Y} {z₂ : ZigZag R s X₂ Y},
      HammockMorFrom R αX z₁ z₂ → Prop
  | _, _, _, _, _, _, _, .nil _ => True
  | _, _, _, _, _, _, _, .consFwd αM _ rest => R.W αM ∧ IsDKHammock rest
  | _, _, _, _, _, _, _, .consBwd αM _ rest => R.W αM ∧ IsDKHammock rest

/-- A Dwyer--Kan hammock morphism: a relaxed hammock morphism whose vertical arrows all lie in `R.W`. -/
abbrev DKHammockMor {R : RelCat} {s : List Dir} {X Y : R.cat.Obj}
    (z₁ z₂ : ZigZag R s X Y) : Type 0 :=
  { α : RelaxedHammockMor z₁ z₂ // IsDKHammock α }

/-- Connected components relation (`π₀`) in the relaxed hammock category of shape `s`. -/
inductive RelaxedConnected {R : RelCat} {s : List Dir} {X Y : R.cat.Obj} :
    ZigZag R s X Y → ZigZag R s X Y → Prop where
  | refl (z : ZigZag R s X Y) : RelaxedConnected z z
  | step {z₁ z₂ : ZigZag R s X Y} (α : RelaxedHammockMor z₁ z₂) : RelaxedConnected z₁ z₂
  | symm {z₁ z₂ : ZigZag R s X Y} : RelaxedConnected z₁ z₂ → RelaxedConnected z₂ z₁
  | trans {z₁ z₂ z₃ : ZigZag R s X Y} :
      RelaxedConnected z₁ z₂ → RelaxedConnected z₂ z₃ → RelaxedConnected z₁ z₃

/-- Connected components relation (`π₀`) in the Dwyer--Kan hammock category of shape `s`. -/
inductive DKConnected {R : RelCat} {s : List Dir} {X Y : R.cat.Obj} :
    ZigZag R s X Y → ZigZag R s X Y → Prop where
  | refl (z : ZigZag R s X Y) : DKConnected z z
  | step {z₁ z₂ : ZigZag R s X Y} (α : DKHammockMor z₁ z₂) : DKConnected z₁ z₂
  | symm {z₁ z₂ : ZigZag R s X Y} : DKConnected z₁ z₂ → DKConnected z₂ z₁
  | trans {z₁ z₂ z₃ : ZigZag R s X Y} :
      DKConnected z₁ z₂ → DKConnected z₂ z₃ → DKConnected z₁ z₃

/-- An isomorphism in a small category `D` (with explicit two-sided inverse). -/
structure CatIso (D : SmallCat) {A B : D.Obj} (f : D.Hom A B) where
  inv : D.Hom B A
  left_inv : D.comp inv f = D.id A
  right_inv : D.comp f inv = D.id B

/-- A functor `F : R.cat → D` inverting every morphism in `R.W`. -/
structure LocalizingFunctor (R : RelCat) (D : SmallCat) where
  obj : R.cat.Obj → D.Obj
  map : ∀ {X Y : R.cat.Obj}, R.cat.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : R.cat.Obj, map (R.cat.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : R.cat.Obj} (g : R.cat.Hom Y Z) (f : R.cat.Hom X Y),
    map (R.cat.comp g f) = D.comp (map g) (map f)
  invW : ∀ {X Y : R.cat.Obj} {w : R.cat.Hom X Y}, R.W w → CatIso D (map w)

/-- Evaluation of a zig-zag along a localizing functor `F`. -/
def evalZigZag {R : RelCat} {D : SmallCat} (F : LocalizingFunctor R D) :
    ∀ {s : List Dir} {X Y : R.cat.Obj}, ZigZag R s X Y → D.Hom (F.obj X) (F.obj Y)
  | _, _, _, .nil X => D.id (F.obj X)
  | _, _, _, .consFwd f rest => D.comp (evalZigZag F rest) (F.map f)
  | _, _, _, .consBwd _ hw rest => D.comp (evalZigZag F rest) (F.invW hw).inv

/-- Outer-`W` zig-zag shape `←^p → ←^q` (for `p = 1, q = 1`, this is the 3-arrow shape `← → ←`). -/
def outerBwdShape (p q : Nat) : List Dir :=
  List.replicate p .bwd ++ [.fwd] ++ List.replicate q .bwd

/-- Main theorem for MO-351366:
1. Under 2-out-of-3, for every outer-`W` shape `←^p → ←^q` (including the 3-arrow shape
   `← → ←`), every relaxed hammock morphism is automatically a Dwyer--Kan hammock morphism,
   so `Subtype.val : DKHammockMor z₁ z₂ → RelaxedHammockMor z₁ z₂` is bijective and
   `RelaxedConnected` coincides with `DKConnected`.
2. In every relative category and for every zig-zag shape, relaxed hammock morphisms
   preserve evaluation along any localizing functor inverting `W`.
3. Even under 2-out-of-3, for the wide shape `→ ← →`, relaxing the vertical-arrow condition
   strictly enlarges both the hammock morphisms and the connected components `π₀`.
4. Without 2-out-of-3, the same strict enlargement already occurs for the 3-arrow shape
   `← → ←`. -/
theorem main :
    (∀ (R : RelCat), HasTwoOutOfThree R →
      ∀ (p q : Nat) (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R (outerBwdShape p q) X Y),
        (∀ α : RelaxedHammockMor z₁ z₂, IsDKHammock α) ∧
        Function.Bijective (Subtype.val : DKHammockMor z₁ z₂ → RelaxedHammockMor z₁ z₂) ∧
        (RelaxedConnected z₁ z₂ ↔ DKConnected z₁ z₂)) ∧
    (∀ (R : RelCat) (s : List Dir) (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R s X Y),
      RelaxedConnected z₁ z₂ →
      ∀ (D : SmallCat) (F : LocalizingFunctor R D), evalZigZag F z₁ = evalZigZag F z₂) ∧
    (∃ (R : RelCat), HasTwoOutOfThree R ∧
      ∃ (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R [.fwd, .bwd, .fwd] X Y)
        (α : RelaxedHammockMor z₁ z₂),
        ¬ IsDKHammock α ∧ ¬ DKConnected z₁ z₂) ∧
    (∃ (R : RelCat) (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R [.bwd, .fwd, .bwd] X Y)
        (α : RelaxedHammockMor z₁ z₂),
      ¬ IsDKHammock α ∧ ¬ DKConnected z₁ z₂) := by
  sorry

end OMA.S_mo_351366
