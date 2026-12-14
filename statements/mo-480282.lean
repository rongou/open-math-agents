import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

namespace OMA.S_mo_480282

open CategoryTheory Category Limits

universe v u

/-- A cofibration category `(𝒞, W, C)` in the sense of Brown, Baues, and Radulescu-Banu:
- `W` (weak equivalences) contains all isomorphisms and satisfies the 2-out-of-3 property;
- `C` (cofibrations) contains all isomorphisms and is closed under composition;
- `𝒞` has an initial object and every object is cofibrant (`⊥_ 𝒞 ⟶ X` is in `C`);
- pushouts along cofibrations exist, and both `C` and `C ⊓ W` are stable under pushout;
- every morphism factors as a cofibration followed by a weak equivalence. -/
structure CofibrationCategory (𝒞 : Type u) [Category.{v} 𝒞] where
  W : MorphismProperty 𝒞
  C : MorphismProperty 𝒞
  iso_mem_W : ∀ {X Y : 𝒞} (f : X ⟶ Y) [IsIso f], W f
  iso_mem_C : ∀ {X Y : 𝒞} (f : X ⟶ Y) [IsIso f], C f
  W_two_out_of_three : W.HasTwoOutOfThreeProperty
  C_comp : ∀ {X Y Z : 𝒞} {f : X ⟶ Y} {g : Y ⟶ Z}, C f → C g → C (f ≫ g)
  hasInitial : HasInitial 𝒞
  initial_C : ∀ X : 𝒞, @C (@initial 𝒞 _ hasInitial) X (@initial.to 𝒞 _ hasInitial X)
  hasPushout_of_C : ∀ {X Y Z : 𝒞} {f : X ⟶ Y} (g : X ⟶ Z), C f → HasPushout f g
  C_pushout : ∀ {X Y Z P : 𝒞} {f : X ⟶ Y} {g : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P},
    IsPushout f g inl inr → C f → C inr
  CW_pushout : ∀ {X Y Z P : 𝒞} {f : X ⟶ Y} {g : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P},
    IsPushout f g inl inr → C f → W f → W inr
  factor : ∀ {X Y : 𝒞} (f : X ⟶ Y),
    ∃ (Z : 𝒞) (i : X ⟶ Z) (p : Z ⟶ Y), C i ∧ W p ∧ i ≫ p = f

/-- Levelwise weak equivalences on sequential diagrams `ℕ ⥤ 𝒞` (over the direct Reedy category
`0 → 1 → 2 → ⋯`). -/
def reedyW {𝒞 : Type u} [Category.{v} 𝒞] (K : CofibrationCategory 𝒞) :
    MorphismProperty (ℕ ⥤ 𝒞) :=
  fun _ _ α => ∀ n : ℕ, K.W (α.app n)

/-- Reedy cofibrations on sequential diagrams `ℕ ⥤ 𝒞`: `α : X ⟶ Y` is a Reedy cofibration if
`α.app 0` is a cofibration and at every step `n → n + 1`, the latching map
`Y n ⨿_{X n} X (n + 1) ⟶ Y (n + 1)` induced by any pushout square is a cofibration. -/
def reedyC {𝒞 : Type u} [Category.{v} 𝒞] (K : CofibrationCategory 𝒞) :
    MorphismProperty (ℕ ⥤ 𝒞) :=
  fun X Y α =>
    K.C (α.app 0) ∧
    ∀ (n : ℕ) (P : 𝒞) (inl : Y.obj n ⟶ P) (inr : X.obj (n + 1) ⟶ P)
      (hpo : IsPushout (α.app n) (X.map (homOfLE (Nat.le_succ n))) inl inr),
      K.C (hpo.desc (Y.map (homOfLE (Nat.le_succ n))) (α.app (n + 1))
        (α.naturality (homOfLE (Nat.le_succ n))).symm)

/-- A sequential diagram `X : ℕ ⥤ 𝒞` is Reedy cofibrant if every transition morphism
`X n ⟶ X (n + 1)` is a cofibration in `K`. -/
def isReedyCofibrant {𝒞 : Type u} [Category.{v} 𝒞] (K : CofibrationCategory 𝒞) :
    ObjectProperty (ℕ ⥤ 𝒞) :=
  fun X => ∀ n : ℕ, K.C (X.map (homOfLE (Nat.le_succ n)))

/-- Closure of a morphism property `P` in `𝒞` under transfinite composition of sequential
`ℕ`-diagrams (for a category with sequential colimits). -/
def ClosedUnderSeqColim {𝒞 : Type u} [Category.{v} 𝒞] [HasColimitsOfShape ℕ 𝒞]
    (P : MorphismProperty 𝒞) : Prop :=
  ∀ T : ℕ ⥤ 𝒞, (∀ n : ℕ, P (T.map (homOfLE (Nat.le_succ n)))) → P (colimit.ι T 0)

/-- Reedy cofibration category structure on sequential diagrams `ℕ ⥤ 𝒞` over the direct Reedy
category `0 → 1 → 2 → ⋯`, and exactness (left-Quillen property) of the colimit functor:
1. Every Reedy cofibration is a levelwise cofibration, and a diagram `X : ℕ ⥤ 𝒞` is Reedy
   cofibrant if and only if the unique morphism from an initial diagram to `X` is a Reedy
   cofibration.
2. The full subcategory `(isReedyCofibrant K).FullSubcategory` of Reedy cofibrant sequential
   diagrams inherits a canonical `CofibrationCategory` structure whose weak equivalences and
   cofibrations are precisely `reedyW K` and `reedyC K`.
3. On all of `ℕ ⥤ 𝒞`, pushouts along Reedy cofibrations exist and preserve both `reedyC K` and
   `reedyC K ⊓ reedyW K`, and every morphism factors as a Reedy cofibration followed by a
   levelwise weak equivalence.
4. When `𝒞` has sequential colimits and `K.C` and `K.C ⊓ K.W` are closed under sequential
   transfinite composition, the colimit functor `colim : (ℕ ⥤ 𝒞) ⥤ 𝒞` is left adjoint to the
   constant diagram functor `Functor.const ℕ`, preserves Reedy cofibrations, preserves Reedy
   acyclic cofibrations, and (Ken Brown's lemma) preserves all levelwise weak equivalences
   between Reedy cofibrant diagrams. -/
theorem main :
    (∀ {𝒞 : Type u} [Category.{v} 𝒞] (K : CofibrationCategory 𝒞),
      (∀ {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y), reedyC K α → ∀ n : ℕ, K.C (α.app n)) ∧
      (∀ (I : ℕ ⥤ 𝒞) (hI : IsInitial I) (X : ℕ ⥤ 𝒞),
        isReedyCofibrant K X ↔ reedyC K (hI.to X)) ∧
      (∃ K_reedy : CofibrationCategory (isReedyCofibrant K).FullSubcategory,
        (∀ {X Y : (isReedyCofibrant K).FullSubcategory} (α : X ⟶ Y),
          K_reedy.W α ↔ reedyW K α.hom) ∧
        (∀ {X Y : (isReedyCofibrant K).FullSubcategory} (α : X ⟶ Y),
          K_reedy.C α ↔ reedyC K α.hom))) ∧
    (∀ {𝒞 : Type u} [Category.{v} 𝒞] (K : CofibrationCategory 𝒞),
      (∀ {X Y Z : ℕ ⥤ 𝒞} {α : X ⟶ Y} (β : X ⟶ Z), reedyC K α → HasPushout α β) ∧
      (∀ {X Y Z P : ℕ ⥤ 𝒞} {α : X ⟶ Y} {β : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P},
        IsPushout α β inl inr → reedyC K α → reedyC K inr) ∧
      (∀ {X Y Z P : ℕ ⥤ 𝒞} {α : X ⟶ Y} {β : X ⟶ Z} {inl : Y ⟶ P} {inr : Z ⟶ P},
        IsPushout α β inl inr → reedyC K α → reedyW K α → reedyW K inr) ∧
      (∀ {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y),
        ∃ (Z : ℕ ⥤ 𝒞) (i : X ⟶ Z) (p : Z ⟶ Y), reedyC K i ∧ reedyW K p ∧ i ≫ p = α)) ∧
    (∀ {𝒞 : Type u} [Category.{v} 𝒞] (K : CofibrationCategory 𝒞) [HasColimitsOfShape ℕ 𝒞],
      ClosedUnderSeqColim K.C →
      ClosedUnderSeqColim (K.C ⊓ K.W) →
      Functor.IsLeftAdjoint (colim (J := ℕ) (C := 𝒞)) ∧
      (∀ {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y), reedyC K α → K.C (colim.map α)) ∧
      (∀ {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y), reedyC K α → reedyW K α →
        K.C (colim.map α) ∧ K.W (colim.map α)) ∧
      (∀ {X Y : ℕ ⥤ 𝒞} (α : X ⟶ Y), isReedyCofibrant K X → isReedyCofibrant K Y →
        reedyW K α → K.W (colim.map α))) := by
  sorry

end OMA.S_mo_480282
