import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Equivalence

/-!
# An explicit description of injective fibrations (`mo-113957`)

Formalization answering the question of whether there is a small non-Reedy category `C` for which
the fibrations in the injective model structure on `Gpd^C` (where cofibrations are levelwise
object-injective functors and weak equivalences are levelwise equivalences of groupoids) admit an
explicit characterization:
1. The one-object category `BZ2` (`B(ℤ/2)`) admits no Reedy category structure.
2. A morphism `p : X → Y` in `Gpd^{B(ℤ/2)}` (a `ℤ/2`-equivariant functor between small groupoids
   with strict involutions) is an injective fibration (has the right lifting property against all
   injective trivial cofibrations) if and only if:
   (a) its underlying functor is an isofibration of groupoids, and
   (b) every homotopy fixed point `(x, u : x ⟶ σ_X(x))` in `X` equipped with an isomorphism
       `f : p(x) ⟶ y` to a strict fixed point `y ∈ Y^{ℤ/2}` compatible with `p(u)` lifts to a
       strict fixed point `x' ∈ X^{ℤ/2}` and compatible isomorphism `g : x ⟶ x'`.
3. Injective fibrations in `Gpd^{B(ℤ/2)}` are strictly stronger than levelwise isofibrations:
   there exists a `ℤ/2`-equivariant functor whose underlying functor is an isofibration (even an
   equivalence) that is not an injective fibration.
-/

namespace OMA.S_mo_113957

open CategoryTheory

/-- The one-object small category `B(ℤ/2)` with automorphism group `ℤ/2` (`Bool` under `xor`). -/
structure BZ2Obj where
  unit : Unit

instance : Category.{0, 0} BZ2Obj where
  Hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  id_comp a := by cases a <;> rfl
  comp_id a := by cases a <;> rfl
  assoc a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- A Reedy structure on a small category `C` consists of a degree function `deg : C → ℕ` and
wide subcategories `direct` (strictly raising degree on non-identities) and `inverse` (strictly
lowering degree on non-identities) such that every morphism factors as an inverse morphism
followed by a direct morphism. -/
structure ReedyStructure (C : Type) [Category.{0, 0} C] where
  deg : C → ℕ
  direct : ∀ {x y : C}, (x ⟶ y) → Prop
  inverse : ∀ {x y : C}, (x ⟶ y) → Prop
  direct_id : ∀ x : C, direct (𝟙 x)
  inverse_id : ∀ x : C, inverse (𝟙 x)
  direct_deg : ∀ {x y : C} (f : x ⟶ y), direct f → (x = y → HEq f (𝟙 x)) ∨ deg x < deg y
  inverse_deg : ∀ {x y : C} (f : x ⟶ y), inverse f → (x = y → HEq f (𝟙 x)) ∨ deg y < deg x
  factor : ∀ {x z : C} (f : x ⟶ z),
    ∃ (y : C) (f₁ : x ⟶ y) (f₂ : y ⟶ z), inverse f₁ ∧ direct f₂ ∧ f₁ ≫ f₂ = f

/-- An object of `Gpd^{B(ℤ/2)}`: a small groupoid equipped with a strict involution `σ`. -/
structure Z2Groupoid where
  obj : Type
  [grp : Groupoid.{0, 0} obj]
  act : obj ⥤ obj
  act_inv : act ⋙ act = 𝟭 obj

instance (X : Z2Groupoid) : Groupoid.{0, 0} X.obj := X.grp

/-- A morphism in `Gpd^{B(ℤ/2)}`: a functor strictly commuting with the involutions. -/
structure Z2Functor (X Y : Z2Groupoid) where
  functor : X.obj ⥤ Y.obj
  comm : X.act ⋙ functor = functor ⋙ Y.act

/-- Composition of `ℤ/2`-equivariant functors. -/
def Z2Functor.comp {X Y Z : Z2Groupoid} (F : Z2Functor X Y) (G : Z2Functor Y Z) :
    Z2Functor X Z where
  functor := F.functor ⋙ G.functor
  comm := by
    rw [← Functor.assoc, F.comm, Functor.assoc, G.comm, ← Functor.assoc]

/-- An injective trivial cofibration in `Gpd^{B(ℤ/2)}`: a `ℤ/2`-equivariant functor whose
underlying functor is injective on objects and an equivalence of groupoids. -/
def IsInjectiveTrivialCofib {A B : Z2Groupoid} (i : Z2Functor A B) : Prop :=
  Function.Injective i.functor.obj ∧ i.functor.IsEquivalence

/-- An injective fibration in `Gpd^{B(ℤ/2)}`: a `ℤ/2`-equivariant functor having the right
lifting property against all injective trivial cofibrations. -/
def IsInjectiveFibration {X Y : Z2Groupoid} (p : Z2Functor X Y) : Prop :=
  ∀ {A B : Z2Groupoid} (i : Z2Functor A B),
    IsInjectiveTrivialCofib i →
    ∀ (F : Z2Functor A X) (G : Z2Functor B Y),
      F.comp p = i.comp G →
      ∃ H : Z2Functor B X, i.comp H = F ∧ H.comp p = G

/-- The isomorphism-lifting property (isofibration) for a functor between small groupoids. -/
def IsIsofibration {X Y : Type} [Groupoid.{0, 0} X] [Groupoid.{0, 0} Y] (F : X ⥤ Y) : Prop :=
  ∀ (x : X) (y' : Y) (f : F.obj x ⟶ y'),
    ∃ (x' : X) (hx' : F.obj x' = y') (g : x ⟶ x'), F.map g ≫ eqToHom hx' = f

/-- Explicit equivariant fixed-point lifting condition for `p : X → Y` in `Gpd^{B(ℤ/2)}`:
every homotopy fixed point `(x, u : x ⟶ σ_X x)` with `u ≫ σ_X(u) = 𝟙 x` and every compatible
isomorphism `f : p(x) ⟶ y` to a strict fixed point `y ∈ Y^{ℤ/2}` lifts to a strict fixed point
`x' ∈ X^{ℤ/2}` and compatible isomorphism `g : x ⟶ x'`. -/
def HasHomotopyFixedPointLifting {X Y : Z2Groupoid} (p : Z2Functor X Y) : Prop :=
  ∀ (x : X.obj) (u : x ⟶ X.act.obj x),
    u ≫ X.act.map u ≫ eqToHom (congrArg (fun K => K.obj x) X.act_inv) = 𝟙 x →
    ∀ (y : Y.obj) (hy : Y.act.obj y = y) (f : p.functor.obj x ⟶ y),
      p.functor.map u ≫ eqToHom (congrArg (fun K => K.obj x) p.comm) ≫
        Y.act.map f ≫ eqToHom hy = f →
      ∃ (x' : X.obj) (hx' : X.act.obj x' = x') (hpx' : p.functor.obj x' = y) (g : x ⟶ x'),
        p.functor.map g ≫ eqToHom hpx' = f ∧
        u ≫ X.act.map g ≫ eqToHom hx' = g

/-- Main theorem on explicit injective fibrations in `Gpd^{B(ℤ/2)}` (`mo-113957`):
1. `B(ℤ/2)` admits no Reedy category structure.
2. A morphism `p : X → Y` in `Gpd^{B(ℤ/2)}` is an injective fibration if and only if its
   underlying functor is an isofibration and it satisfies `HasHomotopyFixedPointLifting`.
3. There exists a `ℤ/2`-equivariant functor whose underlying functor is an isofibration (and an
   equivalence) yet is not an injective fibration. -/
theorem main :
    (IsEmpty (ReedyStructure BZ2Obj)) ∧
    (∀ {X Y : Z2Groupoid} (p : Z2Functor X Y),
      IsInjectiveFibration p ↔
        (IsIsofibration p.functor ∧ HasHomotopyFixedPointLifting p)) ∧
    (∃ (X Y : Z2Groupoid) (p : Z2Functor X Y),
      IsIsofibration p.functor ∧ p.functor.IsEquivalence ∧ ¬ IsInjectiveFibration p) := by
  sorry

end OMA.S_mo_113957
