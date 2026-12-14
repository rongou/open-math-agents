import Mathlib.Logic.Basic

/-!
# MathOverflow 195335: Signs associated to self-dual simple objects in a fusion category

This file formalizes the canonical snake-associator scalar `a(X)` attached to a
self-dual simple object `X` in a `K`-linear rigid monoidal category, its exact
relationship with Muger's squared dimension `|X|^2`, pivotal dimensions
`dim_L(X), dim_R(X)`, and the 2nd Frobenius-Schur indicator `nu_2(X)`, together
with explicit realizations over every linearly ordered field `K`:

1. Existence, uniqueness, Muger squared-dimension identity `a(X)^2 = |X|^2`,
   and strong `K`-linear monoidal functor invariance of `a(X)`.
2. Exact pivotal / Frobenius-Schur factorization:
   `dim_L(X) = nu_2(X) * a(X)`, `dim_R(X) = nu_2(X)^(-1) * a(X)`,
   sphericality `dim_L(X) = dim_R(X) <-> nu_2(X)^2 = 1` (whenever `a(X) != 0`),
   and over any linearly ordered field `K`, the sign law
   `sign(dim_L(X)) = nu_2(X) * sign(a(X))` (so `nu_2(X) = sign(a(X))` whenever
   `dim_L(X) > 0` and `nu_2(X)^2 = 1`).
3. Concrete separation in `SuperVect` (`sign(a) = +1`, `nu_2 = -1`, `dim = -1`)
   and anomalous `Vec_{Z/2}^omega` (`sign(a) = -1`, with both positive and
   negative spherical structures).
4. Concrete Tambara-Yamagami realization `TY(V_4, chi, tau)` for both signs
   `tau = +1/2` and `tau = -1/2`, with `a(m) = tau^(-1)`, `|m|^2 = 4`, and
   `sign(a(m)) = sign(tau) = nu_2(m)`.
-/

namespace OMA.S_mo_195335

universe u v

/-- A commutative field structure on a carrier type `K`. -/
structure FieldData (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  eq_or_ne : ∀ a b : K, a = b ∨ a ≠ b

/-- A linearly ordered field structure on `K`. -/
structure OrderedFieldData (K : Type u) extends FieldData K where
  lt : K → K → Prop
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)

/-- `IsSignOf F s x` asserts that `s` is the sign (`+1` or `-1`) of a nonzero
element `x` in an ordered field `F`. -/
def IsSignOf {K : Type u} (F : OrderedFieldData K) (s x : K) : Prop :=
  (s = F.one ∧ F.lt F.zero x) ∨ (s = F.neg F.one ∧ F.lt x F.zero)

/-- A `K`-linear monoidal category with full coherence (pentagon and triangle). -/
structure KLinMonoidalCat {K : Type u} (F : FieldData K) where
  Obj : Type v
  Hom : Obj → Obj → Type v
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f
  hzero : ∀ X Y : Obj, Hom X Y
  hadd : ∀ {X Y : Obj}, Hom X Y → Hom X Y → Hom X Y
  hneg : ∀ {X Y : Obj}, Hom X Y → Hom X Y
  smul : ∀ {X Y : Obj}, K → Hom X Y → Hom X Y
  hadd_assoc : ∀ {X Y : Obj} (f g h : Hom X Y), hadd (hadd f g) h = hadd f (hadd g h)
  hzero_add : ∀ {X Y : Obj} (f : Hom X Y), hadd (hzero X Y) f = f
  hadd_comm : ∀ {X Y : Obj} (f g : Hom X Y), hadd f g = hadd g f
  hadd_left_neg : ∀ {X Y : Obj} (f : Hom X Y), hadd (hneg f) f = hzero X Y
  one_smul : ∀ {X Y : Obj} (f : Hom X Y), smul F.one f = f
  mul_smul : ∀ {X Y : Obj} (a b : K) (f : Hom X Y), smul (F.mul a b) f = smul a (smul b f)
  smul_add : ∀ {X Y : Obj} (a : K) (f g : Hom X Y),
    smul a (hadd f g) = hadd (smul a f) (smul a g)
  add_smul : ∀ {X Y : Obj} (a b : K) (f : Hom X Y),
    smul (F.add a b) f = hadd (smul a f) (smul b f)
  comp_add_left : ∀ {X Y Z : Obj} (g₁ g₂ : Hom Y Z) (f : Hom X Y),
    comp (hadd g₁ g₂) f = hadd (comp g₁ f) (comp g₂ f)
  comp_add_right : ∀ {X Y Z : Obj} (g : Hom Y Z) (f₁ f₂ : Hom X Y),
    comp g (hadd f₁ f₂) = hadd (comp g f₁) (comp g f₂)
  comp_smul_left : ∀ {X Y Z : Obj} (a : K) (g : Hom Y Z) (f : Hom X Y),
    comp (smul a g) f = smul a (comp g f)
  comp_smul_right : ∀ {X Y Z : Obj} (a : K) (g : Hom Y Z) (f : Hom X Y),
    comp g (smul a f) = smul a (comp g f)
  one : Obj
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj},
    Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (g₁ : Hom Y₁ Z₁) (f₁ : Hom X₁ Y₁) (g₂ : Hom Y₂ Z₂) (f₂ : Hom X₂ Y₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  tensor_add_left : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (f₁ f₂ : Hom X₁ Y₁) (g : Hom X₂ Y₂),
    tensorHom (hadd f₁ f₂) g = hadd (tensorHom f₁ g) (tensorHom f₂ g)
  tensor_add_right : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (f : Hom X₁ Y₁) (g₁ g₂ : Hom X₂ Y₂),
    tensorHom f (hadd g₁ g₂) = hadd (tensorHom f g₁) (tensorHom f g₂)
  tensor_smul_left : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (a : K) (f : Hom X₁ Y₁) (g : Hom X₂ Y₂),
    tensorHom (smul a f) g = smul a (tensorHom f g)
  tensor_smul_right : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (a : K) (f : Hom X₁ Y₁) (g : Hom X₂ Y₂),
    tensorHom f (smul a g) = smul a (tensorHom f g)
  assoc : ∀ X Y Z : Obj, Hom (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assocInv : ∀ X Y Z : Obj, Hom (tensorObj X (tensorObj Y Z)) (tensorObj (tensorObj X Y) Z)
  assoc_inv_l : ∀ X Y Z : Obj, comp (assocInv X Y Z) (assoc X Y Z) = id (tensorObj (tensorObj X Y) Z)
  assoc_inv_r : ∀ X Y Z : Obj, comp (assoc X Y Z) (assocInv X Y Z) = id (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f : Hom X₁ Y₁) (g : Hom X₂ Y₂) (h : Hom X₃ Y₃),
    comp (assoc Y₁ Y₂ Y₃) (tensorHom (tensorHom f g) h) =
    comp (tensorHom f (tensorHom g h)) (assoc X₁ X₂ X₃)
  lunit : ∀ X : Obj, Hom (tensorObj one X) X
  lunitInv : ∀ X : Obj, Hom X (tensorObj one X)
  lunit_inv_l : ∀ X : Obj, comp (lunitInv X) (lunit X) = id (tensorObj one X)
  lunit_inv_r : ∀ X : Obj, comp (lunit X) (lunitInv X) = id X
  lunit_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (lunit Y) (tensorHom (id one) f) = comp f (lunit X)
  runit : ∀ X : Obj, Hom (tensorObj X one) X
  runitInv : ∀ X : Obj, Hom X (tensorObj X one)
  runit_inv_l : ∀ X : Obj, comp (runitInv X) (runit X) = id (tensorObj X one)
  runit_inv_r : ∀ X : Obj, comp (runit X) (runitInv X) = id X
  runit_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (runit Y) (tensorHom f (id one)) = comp f (runit X)
  pentagon : ∀ W X Y Z : Obj,
    comp (assoc W X (tensorObj Y Z)) (assoc (tensorObj W X) Y Z) =
    comp (tensorHom (id W) (assoc X Y Z))
      (comp (assoc W (tensorObj X Y) Z) (tensorHom (assoc W X Y) (id Z)))
  triangle : ∀ X Y : Obj,
    comp (tensorHom (id X) (lunit Y)) (assoc X one Y) = tensorHom (runit X) (id Y)

/-- An isomorphism in a `K`-linear monoidal category. -/
structure Iso {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

/-- An object is simple (absolutely simple over `K`) if its endomorphism algebra
is one-dimensional, spanned by `id X`. -/
def IsSimple {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F) (X : C.Obj) : Prop :=
  C.id X ≠ C.hzero X X ∧ ∀ f : C.Hom X X, ∃ c : K, f = C.smul c (C.id X)

/-- The left snake composite `Y -> Y ⊗ 1 -> Y ⊗ (X ⊗ Y) -> (Y ⊗ X) ⊗ Y -> 1 ⊗ Y -> Y`. -/
def leftSnake {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F)
    {X Y : C.Obj} (ev : C.Hom (C.tensorObj Y X) C.one)
    (coev : C.Hom C.one (C.tensorObj X Y)) : C.Hom Y Y :=
  C.comp (C.lunit Y)
    (C.comp (C.tensorHom ev (C.id Y))
      (C.comp (C.assocInv Y X Y)
        (C.comp (C.tensorHom (C.id Y) coev) (C.runitInv Y))))

/-- The right snake composite `X -> 1 ⊗ X -> (X ⊗ Y) ⊗ X -> X ⊗ (Y ⊗ X) -> X ⊗ 1 -> X`. -/
def rightSnake {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F)
    {X Y : C.Obj} (ev : C.Hom (C.tensorObj Y X) C.one)
    (coev : C.Hom C.one (C.tensorObj X Y)) : C.Hom X X :=
  C.comp (C.runit X)
    (C.comp (C.tensorHom (C.id X) ev)
      (C.comp (C.assoc X Y X)
        (C.comp (C.tensorHom coev (C.id X)) (C.lunitInv X))))

/-- A left duality exhibiting `Y` as a left dual of `X`. -/
structure LeftDual {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F)
    (X Y : C.Obj) where
  ev : C.Hom (C.tensorObj Y X) C.one
  coev : C.Hom C.one (C.tensorObj X Y)
  snake_left : leftSnake C ev coev = C.id Y
  snake_right : rightSnake C ev coev = C.id X

/-- A right duality exhibiting `Z` as a right dual of `X`. -/
def RightDual {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F)
    (X Z : C.Obj) : Type v :=
  LeftDual C Z X

/-- `IsSnakeInvariant C X a` states that for every nonzero pairing
`ev : X ⊗ X -> 1` and nonzero copairing `coev : 1 -> X ⊗ X`, the left and right
snakes share a common nonzero scalar `s` and the loop `ev ∘ coev` equals `a * s`. -/
def IsSnakeInvariant {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F)
    (X : C.Obj) (a : K) : Prop :=
  ∀ (ev : C.Hom (C.tensorObj X X) C.one) (coev : C.Hom C.one (C.tensorObj X X)),
    ev ≠ C.hzero (C.tensorObj X X) C.one →
    coev ≠ C.hzero C.one (C.tensorObj X X) →
    ∃ s : K, s ≠ F.zero ∧
      leftSnake C ev coev = C.smul s (C.id X) ∧
      rightSnake C ev coev = C.smul s (C.id X) ∧
      C.comp ev coev = C.smul (F.mul a s) (C.id C.one)

/-- `IsMugerSqDim C X sq` states that for every left dual `(Y, dL)`, right dual
`(Z, dR)`, and isomorphism `ψ : Y ≅ Z`, the Muger squared dimension product
equals `sq • id 1`. -/
def IsMugerSqDim {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F)
    (X : C.Obj) (sq : K) : Prop :=
  ∀ {Y Z : C.Obj} (dL : LeftDual C X Y) (dR : RightDual C X Z) (ψ : Iso C Y Z),
    C.comp (C.comp dL.ev (C.comp (C.tensorHom ψ.inv (C.id X)) dR.coev))
      (C.comp dR.ev (C.comp (C.tensorHom (C.id X) ψ.hom) dL.coev)) =
    C.smul sq (C.id C.one)

/-- The left-dual transpose `f* : Z -> Y` of a morphism `f : X -> Y` with
respect to left dualities `d₁ : LeftDual C X Y` and `d₂ : LeftDual C Y Z`. -/
def dualHom {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F)
    {X Y Z : C.Obj} (d₁ : LeftDual C X Y) (d₂ : LeftDual C Y Z)
    (f : C.Hom X Y) : C.Hom Z Y :=
  C.comp (C.lunit Y)
    (C.comp (C.tensorHom d₂.ev (C.id Y))
      (C.comp (C.assocInv Z Y Y)
        (C.comp (C.tensorHom (C.id Z) (C.comp (C.tensorHom f (C.id Y)) d₁.coev))
          (C.runitInv Z))))

/-- The 2nd Frobenius-Schur indicator `nu_2(X)` relative to double-duality
`(d₁, d₂)` and pivotal isomorphism `j : X ≅ X**`: for every self-duality
isomorphism `φ : X ≅ X*`, `φ⁻¹ ∘ φ* ∘ j = nu • id X`. -/
def IsFS2 {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F)
    {X Y Z : C.Obj} (d₁ : LeftDual C X Y) (d₂ : LeftDual C Y Z)
    (j : Iso C X Z) (ν : K) : Prop :=
  ∀ φ : Iso C X Y,
    C.comp φ.inv (C.comp (dualHom C d₁ d₂ φ.hom) j.hom) = C.smul ν (C.id X)

/-- The left pivotal (quantum) dimension `dim_L(X)` via `d₂.ev ∘ (j ⊗ id Y) ∘ d₁.coev`. -/
def IsLeftPivDim {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F)
    {X Y Z : C.Obj} (d₁ : LeftDual C X Y) (d₂ : LeftDual C Y Z)
    (j : Iso C X Z) (d : K) : Prop :=
  C.comp d₂.ev (C.comp (C.tensorHom j.hom (C.id Y)) d₁.coev) = C.smul d (C.id C.one)

/-- The right pivotal (quantum) dimension `dim_R(X)` via `d₁.ev ∘ (id Y ⊗ j⁻¹) ∘ d₂.coev`. -/
def IsRightPivDim {K : Type u} {F : FieldData K} (C : KLinMonoidalCat.{u, v} F)
    {X Y Z : C.Obj} (d₁ : LeftDual C X Y) (d₂ : LeftDual C Y Z)
    (j : Iso C X Z) (d : K) : Prop :=
  C.comp d₁.ev (C.comp (C.tensorHom (C.id Y) j.inv) d₂.coev) = C.smul d (C.id C.one)

/-- A strong `K`-linear monoidal functor between `K`-linear monoidal categories. -/
structure KLinMonoidalFunctor {K : Type u} {F : FieldData K}
    (C : KLinMonoidalCat.{u, v} F) (D : KLinMonoidalCat.{u, v} F) where
  mapObj : C.Obj → D.Obj
  mapHom : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (mapObj X) (mapObj Y)
  map_id : ∀ X : C.Obj, mapHom (C.id X) = D.id (mapObj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    mapHom (C.comp g f) = D.comp (mapHom g) (mapHom f)
  map_add : ∀ {X Y : C.Obj} (f g : C.Hom X Y),
    mapHom (C.hadd f g) = D.hadd (mapHom f) (mapHom g)
  map_smul : ∀ {X Y : C.Obj} (a : K) (f : C.Hom X Y),
    mapHom (C.smul a f) = D.smul a (mapHom f)
  eps : Iso D D.one (mapObj C.one)
  mu : ∀ X Y : C.Obj, Iso D (D.tensorObj (mapObj X) (mapObj Y)) (mapObj (C.tensorObj X Y))
  mu_nat : ∀ {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂),
    D.comp (mapHom (C.tensorHom f g)) (mu X₁ X₂).hom =
    D.comp (mu Y₁ Y₂).hom (D.tensorHom (mapHom f) (mapHom g))
  mu_assoc : ∀ X Y Z : C.Obj,
    D.comp (mapHom (C.assoc X Y Z))
      (D.comp (mu (C.tensorObj X Y) Z).hom (D.tensorHom (mu X Y).hom (D.id (mapObj Z)))) =
    D.comp (mu X (C.tensorObj Y Z)).hom
      (D.comp (D.tensorHom (D.id (mapObj X)) (mu Y Z).hom)
        (D.assoc (mapObj X) (mapObj Y) (mapObj Z)))
  mu_lunit : ∀ X : C.Obj,
    D.comp (mapHom (C.lunit X))
      (D.comp (mu C.one X).hom (D.tensorHom eps.hom (D.id (mapObj X)))) =
    D.lunit (mapObj X)
  mu_runit : ∀ X : C.Obj,
    D.comp (mapHom (C.runit X))
      (D.comp (mu X C.one).hom (D.tensorHom (D.id (mapObj X)) eps.hom)) =
    D.runit (mapObj X)

/-- Main theorem resolving MathOverflow 195335:
1. Canonical snake invariant `a(X)` exists uniquely, satisfies
   `a(X)^2 = |X|^2` (Muger's squared dimension), and is preserved by every
   strong `K`-linear monoidal functor.
2. Exact pivotal / Frobenius-Schur factorization `dim_L(X) = nu_2(X) * a(X)`,
   `dim_R(X) = nu_2(X)^(-1) * a(X)`, sphericality `dim_L = dim_R <-> nu_2^2 = 1`
   (when `a != 0`), and the exact sign relation `sign(dim_L(X)) = nu_2(X) * sign(a(X))`.
3. Concrete realizations over every ordered field `K` of `SuperVect`
   (`sign(a) = +1`, `nu_2 = -1`, `dim = -1`) and anomalous `Vec_{Z/2}^omega`
   (`sign(a) = -1` with both spherical structures).
4. Concrete Tambara-Yamagami realizations `TY(V_4, chi, tau)` for both signs
   `tau = +1/2` and `tau = -1/2`, with `a(m) = tau^(-1)`, `|m|^2 = 4`, and
   `sign(a(m)) = sign(tau) = nu_2(m)`. -/
theorem main :
    (∀ {K : Type u} (F : FieldData K) (C : KLinMonoidalCat.{u, v} F) (X : C.Obj),
      IsSimple C C.one → IsSimple C X → Nonempty (LeftDual C X X) →
      ∃ a : K,
        IsSnakeInvariant C X a ∧
        (∀ a' : K, IsSnakeInvariant C X a' → a' = a) ∧
        IsMugerSqDim C X (F.mul a a) ∧
        (∀ (D : KLinMonoidalCat.{u, v} F) (G : KLinMonoidalFunctor C D),
          IsSimple D D.one → IsSimple D (G.mapObj X) →
          IsSnakeInvariant D (G.mapObj X) a)) ∧
    (∀ {K : Type u} (F : OrderedFieldData K)
      (C : KLinMonoidalCat.{u, v} F.toFieldData) {X Y Z : C.Obj}
      (d₁ : LeftDual C X Y) (d₂ : LeftDual C Y Z)
      (φ₀ : Iso C X Y) (j : Iso C X Z),
      IsSimple C C.one → IsSimple C X →
      ∃ a ν dL dR : K,
        ν ≠ F.zero ∧
        IsSnakeInvariant C X a ∧
        IsFS2 C d₁ d₂ j ν ∧
        IsLeftPivDim C d₁ d₂ j dL ∧
        IsRightPivDim C d₁ d₂ j dR ∧
        dL = F.mul ν a ∧
        dR = F.mul (F.inv ν) a ∧
        F.mul dL dR = F.mul a a ∧
        (a ≠ F.zero → (dL = dR ↔ F.mul ν ν = F.one)) ∧
        (F.lt F.zero dL → F.mul ν ν = F.one → IsSignOf F ν a) ∧
        (∀ s : K, IsSignOf F s a → F.mul ν ν = F.one →
          IsSignOf F (F.mul ν s) dL)) ∧
    (∀ {K : Type u} (F : OrderedFieldData K),
      (∃ (C : KLinMonoidalCat.{u, u} F.toFieldData) (X : C.Obj)
          (d : LeftDual C X X) (j : Iso C X X),
        IsSimple C C.one ∧ IsSimple C X ∧
        IsSnakeInvariant C X F.one ∧
        IsSignOf F F.one F.one ∧
        IsFS2 C d d j (F.neg F.one) ∧
        IsLeftPivDim C d d j (F.neg F.one) ∧
        IsRightPivDim C d d j (F.neg F.one) ∧
        IsMugerSqDim C X F.one) ∧
      (∃ (C : KLinMonoidalCat.{u, u} F.toFieldData) (X : C.Obj)
          (d : LeftDual C X X) (jPos jNeg : Iso C X X),
        IsSimple C C.one ∧ IsSimple C X ∧
        IsSnakeInvariant C X (F.neg F.one) ∧
        IsSignOf F (F.neg F.one) (F.neg F.one) ∧
        IsMugerSqDim C X F.one ∧
        IsLeftPivDim C d d jPos F.one ∧
        IsRightPivDim C d d jPos F.one ∧
        IsFS2 C d d jPos (F.neg F.one) ∧
        IsLeftPivDim C d d jNeg (F.neg F.one) ∧
        IsRightPivDim C d d jNeg (F.neg F.one) ∧
        IsFS2 C d d jNeg F.one)) ∧
    (∀ {K : Type u} (F : OrderedFieldData K),
      let four := F.add (F.add F.one F.one) (F.add F.one F.one)
      (∃ τPos τNeg : K,
        F.lt F.zero τPos ∧ F.lt τNeg F.zero ∧
        F.mul four (F.mul τPos τPos) = F.one ∧
        F.mul four (F.mul τNeg τNeg) = F.one) ∧
      (∀ τ : K, F.mul four (F.mul τ τ) = F.one →
        ∃ (C : KLinMonoidalCat.{u, u} F.toFieldData) (m : C.Obj)
          (d : LeftDual C m m) (j : Iso C m m),
          IsSimple C C.one ∧ IsSimple C m ∧
          IsSnakeInvariant C m (F.inv τ) ∧
          IsMugerSqDim C m four ∧
          (∀ s : K, IsSignOf F s τ →
            IsSignOf F s (F.inv τ) ∧
            IsFS2 C d d j s ∧
            IsLeftPivDim C d d j (F.mul s (F.inv τ)) ∧
            IsRightPivDim C d d j (F.mul s (F.inv τ)) ∧
            F.lt F.zero (F.mul s (F.inv τ))))) := by
  sorry

end OMA.S_mo_195335
