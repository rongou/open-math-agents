import Mathlib.CategoryTheory.Functor.Category

/-!
# Cofibrations in a Category of Fibrant Objects (MO-304576)

We formalize the theory of cofibrations and cofibrant objects in Brown's
category of fibrant objects (CFO), together with the Kamps–Porter cylinder
characterization:

1. **Cofibrant objects via LLP vs. sections of trivial fibrations**:
   An object `A` is cofibrant (projective with respect to all trivial fibrations)
   if and only if every trivial fibration `p : E ⟶ A` admits a section `s : A ⟶ E`.
   When the category has an initial object `⊥`, this is equivalent to `⊥ ⟶ A`
   having the left lifting property (LLP) with respect to all trivial fibrations.
2. **Brown's Factorization Lemma**:
   Every morphism `f : A ⟶ B` in a CFO factors as `f = j ≫ p` where `j : A ⟶ E`
   is a section of a trivial fibration `q : E ⟶ A` (hence a weak equivalence) and
   `p : E ⟶ B` is a fibration, with `q ≫ f` right homotopic to `p` via the path
   object of `B`.
3. **Homotopy surjectivity of `Hom(A, -)` on cofibrant objects**:
   If `A` is cofibrant and `w : X ⟶ Y` is a weak equivalence, then postcomposition
   `f ↦ f ≫ w` is surjective onto `Hom(A, Y)` up to right homotopy.
4. **Kamps–Porter Cylinder Characterization**:
   For a cylinder functor `(I, e₀, e₁, σ)` on a category `C`, a morphism `i : A ⟶ X`
   makes `(I.obj X, I.map i, e₀.app X)` a weak pushout of `(e₀.app A, i)` if and
   only if `i` satisfies the Homotopy Extension Property for `(I, e₀)`.
-/

namespace OMA.S_mo_304576

open CategoryTheory

/-- Left lifting property of `i : A ⟶ B` with respect to `p : E ⟶ Y`. -/
def HasLLP {C : Type*} [Category C] {A B E Y : C} (i : A ⟶ B) (p : E ⟶ Y) : Prop :=
  ∀ (u : A ⟶ E) (v : B ⟶ Y), u ≫ p = i ≫ v →
    ∃ l : B ⟶ E, i ≫ l = u ∧ l ≫ p = v

/-- Explicit binary product data in a category `C`. -/
structure BinProdData {C : Type*} [Category C] (X Y : C) where
  obj : C
  fst : obj ⟶ X
  snd : obj ⟶ Y
  lift : ∀ {Z : C}, (Z ⟶ X) → (Z ⟶ Y) → (Z ⟶ obj)
  lift_fst : ∀ {Z : C} (f : Z ⟶ X) (g : Z ⟶ Y), lift f g ≫ fst = f
  lift_snd : ∀ {Z : C} (f : Z ⟶ X) (g : Z ⟶ Y), lift f g ≫ snd = g
  lift_uniq : ∀ {Z : C} (h₁ h₂ : Z ⟶ obj), h₁ ≫ fst = h₂ ≫ fst → h₁ ≫ snd = h₂ ≫ snd → h₁ = h₂

/-- Explicit pullback data of `f : A ⟶ B` along `p : E ⟶ B`. -/
structure PullbackData {C : Type*} [Category C] {A B E : C} (f : A ⟶ B) (p : E ⟶ B) where
  obj : C
  fst : obj ⟶ A
  snd : obj ⟶ E
  comm : fst ≫ f = snd ≫ p
  lift : ∀ {Z : C} (u : Z ⟶ A) (v : Z ⟶ E), u ≫ f = v ≫ p → (Z ⟶ obj)
  lift_fst : ∀ {Z : C} (u : Z ⟶ A) (v : Z ⟶ E) (h : u ≫ f = v ≫ p), lift u v h ≫ fst = u
  lift_snd : ∀ {Z : C} (u : Z ⟶ A) (v : Z ⟶ E) (h : u ≫ f = v ≫ p), lift u v h ≫ snd = v
  lift_uniq : ∀ {Z : C} (h₁ h₂ : Z ⟶ obj), h₁ ≫ fst = h₂ ≫ fst → h₁ ≫ snd = h₂ ≫ snd → h₁ = h₂

/-- Explicit path object data for an object `X` in a category with fibrations and weak equivalences. -/
structure PathObjectData {C : Type*} [Category C]
    (isFib isWeq : ∀ {X Y : C}, (X ⟶ Y) → Prop) (X : C) where
  obj : C
  refl : X ⟶ obj
  d₀ : obj ⟶ X
  d₁ : obj ⟶ X
  prodXX : BinProdData X X
  refl_weq : isWeq refl
  refl_d₀ : refl ≫ d₀ = 𝟙 X
  refl_d₁ : refl ≫ d₁ = 𝟙 X
  pair_fib : isFib (prodXX.lift d₀ d₁)
  d₀_fib : isFib d₀
  d₁_fib : isFib d₁

/-- Brown's Category of Fibrant Objects (CFO). -/
structure CategoryOfFibrantObjects (C : Type*) [Category C] where
  isFib : ∀ {X Y : C}, (X ⟶ Y) → Prop
  isWeq : ∀ {X Y : C}, (X ⟶ Y) → Prop
  isFib_id : ∀ (X : C), isFib (𝟙 X)
  isWeq_iso : ∀ {X Y : C} (e : X ≅ Y), isWeq e.hom
  isFib_comp : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}, isFib f → isFib g → isFib (f ≫ g)
  twoOutOfThree_comp : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z},
    isWeq f → isWeq g → isWeq (f ≫ g)
  twoOutOfThree_left : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z},
    isWeq f → isWeq (f ≫ g) → isWeq g
  twoOutOfThree_right : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z},
    isWeq g → isWeq (f ≫ g) → isWeq f
  binProd : ∀ (X Y : C), BinProdData X Y
  binProd_fst_fib : ∀ (X Y : C), isFib (binProd X Y).fst
  binProd_snd_fib : ∀ (X Y : C), isFib (binProd X Y).snd
  pullbackAlongFib : ∀ {A B E : C} (f : A ⟶ B) (p : E ⟶ B),
    isFib p →
    ∃ pb : PullbackData f p, isFib pb.fst ∧ (isWeq p → isWeq pb.fst)
  pathObject : ∀ (X : C), PathObjectData isFib isWeq X

/-- A trivial fibration is a morphism that is both a fibration and a weak equivalence. -/
def isTrivFib {C : Type*} [Category C] (F : CategoryOfFibrantObjects C)
    {X Y : C} (p : X ⟶ Y) : Prop :=
  F.isFib p ∧ F.isWeq p

/-- A morphism `i : A ⟶ B` is a cofibration in `F` if it has the LLP with respect to all trivial fibrations. -/
def IsCofibration {C : Type*} [Category C] (F : CategoryOfFibrantObjects C)
    {A B : C} (i : A ⟶ B) : Prop :=
  ∀ {E Y : C} (p : E ⟶ Y), isTrivFib F p → HasLLP i p

/-- An object `A` is cofibrant in `F` if it is projective with respect to all trivial fibrations. -/
def IsCofibrant {C : Type*} [Category C] (F : CategoryOfFibrantObjects C) (A : C) : Prop :=
  ∀ {E B : C} (p : E ⟶ B), isTrivFib F p → ∀ (f : A ⟶ B), ∃ g : A ⟶ E, g ≫ p = f

/-- Right homotopy between `f, g : A ⟶ X` via the path object of `X`. -/
def RightHomotopic {C : Type*} [Category C] (F : CategoryOfFibrantObjects C)
    {A X : C} (f g : A ⟶ X) : Prop :=
  ∃ h : A ⟶ (F.pathObject X).obj,
    h ≫ (F.pathObject X).d₀ = f ∧ h ≫ (F.pathObject X).d₁ = g

/-- A cylinder functor `(I, e₀, e₁, σ)` on a category `C` in the sense of Kamps–Porter. -/
structure CylinderFunctor (C : Type*) [Category C] where
  I : C ⥤ C
  e₀ : 𝟭 C ⟶ I
  e₁ : 𝟭 C ⟶ I
  σ : I ⟶ 𝟭 C
  σ_comp_e₀ : ∀ X : C, e₀.app X ≫ σ.app X = 𝟙 X
  σ_comp_e₁ : ∀ X : C, e₁.app X ≫ σ.app X = 𝟙 X

/-- A commutative square `f ≫ h₁ = g ≫ h₂` is a weak pushout in `C`. -/
def IsWeakPushout {C : Type*} [Category C] {A B D W : C}
    (f : A ⟶ B) (g : A ⟶ D) (h₁ : B ⟶ W) (h₂ : D ⟶ W) : Prop :=
  f ≫ h₁ = g ≫ h₂ ∧
  ∀ {Y : C} (u : B ⟶ Y) (v : D ⟶ Y), f ≫ u = g ≫ v →
    ∃ w : W ⟶ Y, h₁ ≫ w = u ∧ h₂ ≫ w = v

/-- Homotopy Extension Property (HEP) of `i : A ⟶ X` for a cylinder `(I, e₀)`. -/
def HasHEP {C : Type*} [Category C] (cyl : CylinderFunctor C) {A X : C} (i : A ⟶ X) : Prop :=
  ∀ {Y : C} (f : X ⟶ Y) (H : cyl.I.obj A ⟶ Y),
    cyl.e₀.app A ≫ H = i ≫ f →
    ∃ H' : cyl.I.obj X ⟶ Y, cyl.I.map i ≫ H' = H ∧ cyl.e₀.app X ≫ H' = f

theorem main :
    -- 1. Equivalence of cofibrant projectivity, sections of trivial fibrations, and initial-object LLP
    (∀ {C : Type*} [Category C] (F : CategoryOfFibrantObjects C) (A : C),
      (IsCofibrant F A ↔
        ∀ {E : C} (p : E ⟶ A), isTrivFib F p → ∃ s : A ⟶ E, s ≫ p = 𝟙 A) ∧
      (∀ (bot : C) (init : ∀ X : C, bot ⟶ X),
        (∀ {X : C} (u v : bot ⟶ X), u = v) →
        (IsCofibrant F A ↔ IsCofibration F (init A)))) ∧
    -- 2. Brown's Factorization Lemma
    (∀ {C : Type*} [Category C] (F : CategoryOfFibrantObjects C) {A B : C} (f : A ⟶ B),
      ∃ (E : C) (j : A ⟶ E) (q : E ⟶ A) (p : E ⟶ B),
        j ≫ q = 𝟙 A ∧
        isTrivFib F q ∧
        F.isWeq j ∧
        F.isFib p ∧
        j ≫ p = f ∧
        RightHomotopic F (q ≫ f) p) ∧
    -- 3. Homotopy surjectivity of Hom(A, -) along weak equivalences for cofibrant A
    (∀ {C : Type*} [Category C] (F : CategoryOfFibrantObjects C) {A X Y : C}
      (hA : IsCofibrant F A) (w : X ⟶ Y),
      F.isWeq w →
      ∀ g : A ⟶ Y, ∃ f : A ⟶ X, RightHomotopic F (f ≫ w) g) ∧
    -- 4. Kamps–Porter Cylinder Characterization: weak pushout iff HEP
    (∀ {C : Type*} [Category C] (cyl : CylinderFunctor C) {A X : C} (i : A ⟶ X),
      IsWeakPushout (cyl.e₀.app A) i (cyl.I.map i) (cyl.e₀.app X) ↔ HasHEP cyl i) := by
  sorry

end OMA.S_mo_304576
