import Mathlib.Logic.Basic

/-!
# MathOverflow 303293: Morphisms Right Orthogonal to Effective Epimorphisms

In a locally presentable, locally cartesian closed category (or ∞-category) `C`, the class of
effective epimorphisms forms the left class of an orthogonal factorization system `(EffEpi, R)`.
When `C` is a topos (or any 1-category with pullbacks and binary coproducts), the right orthogonal
class `R = EffEpi^⊥` coincides with the class of monomorphisms `Mono`, whereas in a general
factorization system `(L, R)` with `SplitEpi ⊆ L`, `R` is always contained in `Mono` and equals
`Mono` if and only if every monomorphism in `L` is an isomorphism.

We formalize the complete categorical theory in four parts:
1. **Closure & Cancellation Laws of Right-Orthogonal Classes (`L^⊥`)**:
   For any category `C` and any class `L` of morphisms, `RightOrtho C L` contains all isomorphisms,
   is closed under composition, pullbacks (base change), and retracts, and satisfies right
   cancellation (`RightOrtho C L (g ∘ f)` and `IsMono C g` imply `RightOrtho C L f`).
2. **Effective Epimorphisms & Exact Equality `EffEpi^⊥ = Mono`**:
   Every split epimorphism with a kernel pair is an effective epimorphism; every effective
   epimorphism is an epimorphism; every regular monomorphism is in `Epi^⊥`; every monomorphism is
   right orthogonal to every effective epimorphism (`Mono ⊆ EffEpi^⊥`); and in any category with
   binary coproducts, every morphism right orthogonal to split epimorphisms is a monomorphism.
   Hence in any category with kernel pairs and binary coproducts, `EffEpi^⊥ = Mono` identically.
3. **Orthogonal Factorization Systems & General `R = Mono` Criterion**:
   For any orthogonal factorization system `(L, R)` (`IsOFS C L R`), `L ∩ R = Iso`; whenever `C`
   has binary coproducts and `SplitEpi ⊆ L`, we have `R ⊆ Mono`, and `R = Mono` holds if and only
   if `L ∩ Mono ⊆ Iso` (every monomorphism in `L` is an isomorphism).
4. **Explicit Non-Degenerate Witness in `FinPoset`**:
   In the category of finite posets and monotone maps, the identity-on-elements map
   `discToChain : (Fin 2, =) → (Fin 2, ≤)` is both a monomorphism and an epimorphism, is not an
   isomorphism, lies in `EffEpi^⊥`, yet fails to lie in `Epi^⊥` and is not an effective epimorphism,
   strictly separating `Iso ⊂ Epi^⊥ ⊂ Mono = EffEpi^⊥`.
-/

namespace OMA.S_mo_303293

/-- Small category data (objects, morphisms, identity, composition, unit & associativity laws). -/
structure CatData where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- Isomorphism in `C`. -/
def IsIso (C : CatData) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- Monomorphism in `C` (left-cancellable morphism). -/
def IsMono (C : CatData) {X Y : C.Obj} (m : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (a b : C.Hom Z X), C.comp m a = C.comp m b → a = b

/-- Epimorphism in `C` (right-cancellable morphism). -/
def IsEpi (C : CatData) {X Y : C.Obj} (e : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (a b : C.Hom Y Z), C.comp a e = C.comp b e → a = b

/-- Split epimorphism in `C` (morphism admitting a section). -/
def IsSplitEpi (C : CatData) {X Y : C.Obj} (e : C.Hom X Y) : Prop :=
  ∃ s : C.Hom Y X, C.comp e s = C.id Y

/-- Regular monomorphism in `C` (equalizer of a parallel pair). -/
def IsRegMono (C : CatData) {X Y : C.Obj} (m : C.Hom X Y) : Prop :=
  ∃ (Z : C.Obj) (f g : C.Hom Y Z),
    C.comp f m = C.comp g m ∧
    ∀ {T : C.Obj} (u : C.Hom T Y), C.comp f u = C.comp g u →
      ∃ h : C.Hom T X, C.comp m h = u ∧ ∀ h' : C.Hom T X, C.comp m h' = u → h' = h

/-- Pullback square predicate: `f ∘ p₁ = g ∘ p₂` is universal. -/
def IsPullback (C : CatData) {P A B Y : C.Obj}
    (p₁ : C.Hom P A) (p₂ : C.Hom P B) (f : C.Hom A Y) (g : C.Hom B Y) : Prop :=
  C.comp f p₁ = C.comp g p₂ ∧
  ∀ {T : C.Obj} (u : C.Hom T A) (v : C.Hom T B), C.comp f u = C.comp g v →
    ∃ w : C.Hom T P, (C.comp p₁ w = u ∧ C.comp p₂ w = v) ∧
      ∀ w' : C.Hom T P, C.comp p₁ w' = u → C.comp p₂ w' = v → w' = w

/-- Coequalizer predicate for a parallel pair `(p₁, p₂)` and morphism `e`. -/
def IsCoequalizer (C : CatData) {K A B : C.Obj}
    (p₁ p₂ : C.Hom K A) (e : C.Hom A B) : Prop :=
  C.comp e p₁ = C.comp e p₂ ∧
  ∀ {T : C.Obj} (q : C.Hom A T), C.comp q p₁ = C.comp q p₂ →
    ∃ h : C.Hom B T, C.comp h e = q ∧ ∀ h' : C.Hom B T, C.comp h' e = q → h' = h

/-- Effective epimorphism in `C`: coequalizer of its own kernel pair. -/
def IsEffectiveEpi (C : CatData) {A B : C.Obj} (e : C.Hom A B) : Prop :=
  ∃ (K : C.Obj) (p₁ p₂ : C.Hom K A), IsPullback C p₁ p₂ e e ∧ IsCoequalizer C p₁ p₂ e

/-- Unique diagonal lifting / orthogonality `e ⊥ m`. -/
def Ortho (C : CatData) {A B X Y : C.Obj} (e : C.Hom A B) (m : C.Hom X Y) : Prop :=
  ∀ (u : C.Hom A X) (v : C.Hom B Y), C.comp m u = C.comp v e →
    ∃ h : C.Hom B X, (C.comp h e = u ∧ C.comp m h = v) ∧
      ∀ h' : C.Hom B X, C.comp h' e = u → C.comp m h' = v → h' = h

/-- Right orthogonal complement `L^⊥` of a class `L` of morphisms. -/
def RightOrtho (C : CatData) (L : ∀ {A B : C.Obj}, C.Hom A B → Prop)
    {X Y : C.Obj} (m : C.Hom X Y) : Prop :=
  ∀ {A B : C.Obj} (e : C.Hom A B), L e → Ortho C e m

/-- Retract relation in the arrow category: `f` is a retract of `g`. -/
def IsRetract (C : CatData) {A B X Y : C.Obj} (f : C.Hom A B) (g : C.Hom X Y) : Prop :=
  ∃ (i₁ : C.Hom A X) (r₁ : C.Hom X A) (i₂ : C.Hom B Y) (r₂ : C.Hom Y B),
    C.comp r₁ i₁ = C.id A ∧ C.comp r₂ i₂ = C.id B ∧
    C.comp g i₁ = C.comp i₂ f ∧ C.comp f r₁ = C.comp r₂ g

/-- Existence of kernel pairs for all morphisms in `C`. -/
def HasKernelPairs (C : CatData) : Prop :=
  ∀ {A B : C.Obj} (e : C.Hom A B), ∃ (K : C.Obj) (p₁ p₂ : C.Hom K A), IsPullback C p₁ p₂ e e

/-- Existence of binary coproducts in `C`. -/
def HasBinCoprod (C : CatData) : Prop :=
  ∀ (A B : C.Obj), ∃ (S : C.Obj) (inl : C.Hom A S) (inr : C.Hom B S),
    ∀ {T : C.Obj} (f : C.Hom A T) (g : C.Hom B T),
      ∃ h : C.Hom S T, (C.comp h inl = f ∧ C.comp h inr = g) ∧
        ∀ h' : C.Hom S T, C.comp h' inl = f → C.comp h' inr = g → h' = h

/-- Orthogonal factorization system `(L, R)` on `C`. -/
def IsOFS (C : CatData)
    (L R : ∀ {A B : C.Obj}, C.Hom A B → Prop) : Prop :=
  (∀ {X Y : C.Obj} (m : C.Hom X Y), R m ↔ RightOrtho C L m) ∧
  (∀ {A B : C.Obj} (e : C.Hom A B), L e ↔ ∀ {X Y : C.Obj} (m : C.Hom X Y), R m → Ortho C e m) ∧
  (∀ {A B : C.Obj} (f : C.Hom A B), ∃ (M : C.Obj) (l : C.Hom A M) (r : C.Hom M B),
    L l ∧ R r ∧ C.comp r l = f)

/-- Finite poset on `Fin n`. -/
structure FinPoset where
  n : Nat
  le : Fin n → Fin n → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  le_antisym : ∀ {x y}, le x y → le y x → x = y

/-- Monotone map between finite posets. -/
structure PosetHom (A B : FinPoset) where
  toFun : Fin A.n → Fin B.n
  monotone : ∀ {x y}, A.le x y → B.le (toFun x) (toFun y)

/-- Category of finite posets and monotone maps. -/
def finPosetCat : CatData where
  Obj := FinPoset
  Hom := PosetHom
  id := fun A => ⟨fun x => x, fun h => h⟩
  comp := fun g f => ⟨fun x => g.toFun (f.toFun x), fun h => g.monotone (f.monotone h)⟩
  id_comp := fun f => by cases f; rfl
  comp_id := fun f => by cases f; rfl
  comp_assoc := fun _ _ _ => rfl

/-- Discrete 2-element poset `(Fin 2, =)`. -/
def boolDisc : FinPoset where
  n := 2
  le := fun x y => x = y
  le_refl := fun _ => rfl
  le_trans := fun h1 h2 => h1.trans h2
  le_antisym := fun h _ => h

/-- 2-element chain poset `(Fin 2, ≤)`. -/
def boolChain : FinPoset where
  n := 2
  le := fun x y => x.val ≤ y.val
  le_refl := fun _ => Nat.le_refl _
  le_trans := fun h1 h2 => Nat.le_trans h1 h2
  le_antisym := fun h1 h2 => Fin.ext (Nat.le_antisymm h1 h2)

/-- Monotone bijection `discToChain : (Fin 2, =) → (Fin 2, ≤)`. -/
def discToChain : PosetHom boolDisc boolChain where
  toFun := fun x => x
  monotone := fun h => by rw [h]; exact Nat.le_refl _

/--
Main Theorem (MathOverflow 303293 — Morphisms Right Orthogonal to Effective Epimorphisms):

1. **General Closure & Cancellation Laws of `L^⊥`**:
   For any category `C` and morphism class `L`, `RightOrtho C L` contains all isomorphisms, is
   closed under composition, pullbacks, and retracts, and satisfies right cancellation by
   monomorphisms (`RightOrtho C L (g ∘ f)` and `IsMono C g` imply `RightOrtho C L f`).
2. **Effective Epimorphisms & Exact Equality `EffEpi^⊥ = Mono`**:
   - Every split epimorphism with a kernel pair is an effective epimorphism; every effective
     epimorphism is an epimorphism; every regular monomorphism is in `Epi^⊥`;
   - Every monomorphism is right orthogonal to every effective epimorphism (`Mono ⊆ EffEpi^⊥`);
   - In any category with binary coproducts, `SplitEpi^⊥ ⊆ Mono`;
   - In any category with kernel pairs and binary coproducts, `EffEpi^⊥ = Mono` identically.
3. **Orthogonal Factorization Systems & Exact `R = Mono` Criterion**:
   For any OFS `(L, R)` on `C`, `L ∩ R = Iso`; when `C` has binary coproducts and `SplitEpi ⊆ L`,
   `R ⊆ Mono`, and `R = Mono` holds if and only if `L ∩ Mono ⊆ Iso`.
4. **Explicit Non-Degenerate Witness in `finPosetCat`**:
   `discToChain : boolDisc → boolChain` is both mono and epi, not an iso, lies in `EffEpi^⊥`,
   does not lie in `Epi^⊥`, and is not an effective epimorphism.
-/
theorem main :
    -- Part 1: General closure & cancellation laws of L^⊥
    (∀ (C : CatData) (L : ∀ {A B : C.Obj}, C.Hom A B → Prop),
      (∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso C f → RightOrtho C L f) ∧
      (∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
        RightOrtho C L f → RightOrtho C L g → RightOrtho C L (C.comp g f)) ∧
      (∀ {P A B Y : C.Obj} (p₁ : C.Hom P A) (p₂ : C.Hom P B) (f : C.Hom A Y) (g : C.Hom B Y),
        IsPullback C p₁ p₂ f g → RightOrtho C L g → RightOrtho C L p₁) ∧
      (∀ {A B X Y : C.Obj} (f : C.Hom A B) (g : C.Hom X Y),
        IsRetract C f g → RightOrtho C L g → RightOrtho C L f) ∧
      (∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
        RightOrtho C L (C.comp g f) → IsMono C g → RightOrtho C L f)) ∧
    -- Part 2: Effective epimorphisms & exact equality EffEpi^⊥ = Mono
    (∀ (C : CatData),
      (∀ {A B K : C.Obj} (e : C.Hom A B) (p₁ p₂ : C.Hom K A),
        IsSplitEpi C e → IsPullback C p₁ p₂ e e → IsEffectiveEpi C e) ∧
      (∀ {A B : C.Obj} (e : C.Hom A B), IsEffectiveEpi C e → IsEpi C e) ∧
      (∀ {X Y : C.Obj} (m : C.Hom X Y), IsRegMono C m → RightOrtho C (IsEpi C) m) ∧
      (∀ {X Y : C.Obj} (m : C.Hom X Y), IsMono C m → RightOrtho C (IsEffectiveEpi C) m) ∧
      (HasBinCoprod C → ∀ {X Y : C.Obj} (m : C.Hom X Y),
        RightOrtho C (IsSplitEpi C) m → IsMono C m) ∧
      (HasKernelPairs C → HasBinCoprod C → ∀ {X Y : C.Obj} (m : C.Hom X Y),
        RightOrtho C (IsEffectiveEpi C) m ↔ IsMono C m)) ∧
    -- Part 3: Orthogonal factorization systems & R = Mono criterion
    (∀ (C : CatData) (L R : ∀ {A B : C.Obj}, C.Hom A B → Prop),
      IsOFS C L R →
      (∀ {X Y : C.Obj} (f : C.Hom X Y), (L f ∧ R f) ↔ IsIso C f) ∧
      (HasBinCoprod C → (∀ {A B : C.Obj} (e : C.Hom A B), IsSplitEpi C e → L e) →
        (∀ {X Y : C.Obj} (m : C.Hom X Y), R m → IsMono C m) ∧
        ((∀ {X Y : C.Obj} (m : C.Hom X Y), R m ↔ IsMono C m) ↔
          (∀ {A B : C.Obj} (l : C.Hom A B), L l → IsMono C l → IsIso C l)))) ∧
    -- Part 4: Explicit witness in FinPoset separating Iso ⊂ Epi^⊥ ⊂ Mono = EffEpi^⊥
    (IsMono finPosetCat discToChain ∧
      IsEpi finPosetCat discToChain ∧
      ¬ IsIso finPosetCat discToChain ∧
      ¬ RightOrtho finPosetCat (IsEpi finPosetCat) discToChain ∧
      RightOrtho finPosetCat (IsEffectiveEpi finPosetCat) discToChain ∧
      ¬ IsEffectiveEpi finPosetCat discToChain) := by
  sorry

end OMA.S_mo_303293
