import Mathlib

/-!
# Left Quillen functors out of left proper model categories and homotopy pushouts

Source: https://mathoverflow.net/questions/261651

Given a Quillen adjunction `L : A ⇄ B : R` between model categories with `A`
left proper and a span `a ← b → c` in `A` where `b → c` is a cofibration,
`a ⊔_b c` is a homotopy pushout in `A`. The question asks whether
`L(a) ⊔_{L(b)} L(c)` is necessarily a homotopy pushout in `B`.
-/

namespace OMA.S_mo_261651

open CategoryTheory CategoryTheory.Limits

/-- Model category data on a category `C` with finite limits and colimits. -/
structure ModelCategoryData (C : Type) [Category C] where
  weakEquiv : MorphismProperty C
  cofib : MorphismProperty C
  fib : MorphismProperty C
  hasFiniteLimits : HasFiniteLimits C
  hasFiniteColimits : HasFiniteColimits C
  weakEquiv_mul : weakEquiv.IsMultiplicative
  cofib_mul : cofib.IsMultiplicative
  fib_mul : fib.IsMultiplicative
  twoOutOfThree : weakEquiv.HasTwoOutOfThreeProperty
  weakEquiv_retract : weakEquiv.IsStableUnderRetracts
  cofib_retract : cofib.IsStableUnderRetracts
  fib_retract : fib.IsStableUnderRetracts
  llp_cofib_trivFib :
    ∀ {X Y A B : C} (i : X ⟶ Y) (p : A ⟶ B),
      cofib i → fib p → weakEquiv p → HasLiftingProperty i p
  llp_trivCof_fib :
    ∀ {X Y A B : C} (i : X ⟶ Y) (p : A ⟶ B),
      cofib i → weakEquiv i → fib p → HasLiftingProperty i p
  factor_cofib_trivFib :
    ∀ {X Y : C} (f : X ⟶ Y),
      ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y), cofib i ∧ fib p ∧ weakEquiv p ∧ i ≫ p = f
  factor_trivCof_fib :
    ∀ {X Y : C} (f : X ⟶ Y),
      ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y), cofib i ∧ weakEquiv i ∧ fib p ∧ i ≫ p = f

/-- Left properness: pushouts of weak equivalences along cofibrations are weak equivalences. -/
def IsLeftProper {C : Type} [Category C] (M : ModelCategoryData C) : Prop :=
  ∀ {a b c d : C} (f : b ⟶ a) (i : b ⟶ c) (inl : a ⟶ d) (inr : c ⟶ d),
    M.cofib i → M.weakEquiv f → IsPushout f i inl inr → M.weakEquiv inr

/-- Quillen adjunction between model categories `(A, MA)` and `(B, MB)`. -/
def IsQuillenAdjunction {A B : Type} [Category A] [Category B]
    (MA : ModelCategoryData A) (MB : ModelCategoryData B)
    (L : A ⥤ B) (R : B ⥤ A) (_adj : L ⊣ R) : Prop :=
  (∀ {X Y : A} (i : X ⟶ Y), MA.cofib i → MB.cofib (L.map i)) ∧
  (∀ {X Y : A} (i : X ⟶ Y), MA.cofib i → MA.weakEquiv i →
    MB.cofib (L.map i) ∧ MB.weakEquiv (L.map i))

/-- Cofibrancy of an object relative to any initial object. -/
def IsCofibrant {C : Type} [Category C] (M : ModelCategoryData C) (X : C) : Prop :=
  ∀ {I : C} (hI : IsInitial I), M.cofib (hI.to X)

/-- A pushout cocone `x ⟶ p ⟵ z` over `x ⟵ y ⟶ z` is a homotopy pushout in `(B, MB)`
if there is a cofibrant replacement `x' ⟵ y' ⟶ z'` of the span (with at least one
cofibration leg) whose pushout `q` admits a weak equivalence `q ⟶ p` commuting with
the cocone legs. -/
def IsHomotopyPushout {B : Type} [Category B] (MB : ModelCategoryData B)
    {x y z p : B} (f : y ⟶ x) (g : y ⟶ z) (inl : x ⟶ p) (inr : z ⟶ p) : Prop :=
  ∃ (x' y' z' q : B)
    (f' : y' ⟶ x') (g' : y' ⟶ z')
    (wx : x' ⟶ x) (wy : y' ⟶ y) (wz : z' ⟶ z)
    (inl' : x' ⟶ q) (inr' : z' ⟶ q) (φ : q ⟶ p),
    IsCofibrant MB x' ∧ IsCofibrant MB y' ∧ IsCofibrant MB z' ∧
    (MB.cofib f' ∨ MB.cofib g') ∧
    MB.weakEquiv wx ∧ MB.weakEquiv wy ∧ MB.weakEquiv wz ∧
    wy ≫ f = f' ≫ wx ∧ wy ≫ g = g' ≫ wz ∧
    IsPushout f' g' inl' inr' ∧
    inl' ≫ φ = wx ≫ inl ∧ inr' ≫ φ = wz ≫ inr ∧
    MB.weakEquiv φ

/-- Does every Quillen adjunction `L : A ⇄ B : R` with `A` left proper send every
pushout of a span `a ← b ↪ c` (with `b ↪ c` a cofibration in `A`) to a homotopy
pushout `L(a) ⊔_{L(b)} L(c)` in `B`? -/
theorem main :
    ∀ {A B : Type} [SmallCategory A] [SmallCategory B]
      (MA : ModelCategoryData A) (MB : ModelCategoryData B)
      (L : A ⥤ B) (R : B ⥤ A) (adj : L ⊣ R),
      IsLeftProper MA → IsQuillenAdjunction MA MB L R adj →
      ∀ {a b c d : A} (f : b ⟶ a) (i : b ⟶ c) (inl : a ⟶ d) (inr : c ⟶ d),
        MA.cofib i → IsPushout f i inl inr →
        IsHomotopyPushout MB (L.map f) (L.map i) (L.map inl) (L.map inr) := by
  sorry

end OMA.S_mo_261651
