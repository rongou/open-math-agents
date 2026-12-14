import OMAStatements.S_mo_463909
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Proof of MO 463909: Yetter-Drinfeld Modules for Hopf Monads

We prove all parts of `OMA.S_mo_463909.main`:
1. Monoidal lift of any `Bimonad C` to `Monad.Algebra T.toMonad`.
2. Category structure on `YetterDrinfeld T` and strict categorical isomorphism
   `YetterDrinfeld T ≌ Center (Monad.Algebra T.toMonad)` via restriction to
   free `T`-algebras and the explicit split-coequalizer inverse formula.
3. Braided monoidal structure on `YetterDrinfeld T` and `Functor.Braided`
   instance on the equivalence functor.
4. Concrete realization of `X ↦ G × X` on `Type u` as a `HopfMonad (Type u)`
   for every group `G`, together with the canonical bijection between
   `YetterDrinfeld T_G.toBimonad` and `ClassicalGroupYD G`.
-/

universe v u

namespace OMA.S_mo_463909.Proof

open CategoryTheory MonoidalCategory

-- ============================================================================
-- Helper monoidal lemmas
-- ============================================================================

section Helpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private lemma whiskerLeft_comp_tensor {X₁ X₂ Y₁ Y₂ Y₃ : C}
    (g₁ : Y₁ ⟶ Y₂) (f : X₁ ⟶ X₂) (g₂ : Y₂ ⟶ Y₃) :
    (X₁ ◁ g₁) ≫ (f ⊗ₘ g₂) = f ⊗ₘ (g₁ ≫ g₂) := by
  rw [tensorHom_def', ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← tensorHom_def']

private lemma whiskerRight_comp_tensor {X₁ X₂ X₃ Y₁ Y₂ : C}
    (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (g : Y₁ ⟶ Y₂) :
    (f₁ ▷ Y₁) ≫ (f₂ ⊗ₘ g) = (f₁ ≫ f₂) ⊗ₘ g := by
  rw [tensorHom_def, ← Category.assoc, ← comp_whiskerRight, ← tensorHom_def]

private lemma tensor_comp_whiskerLeft {X₁ X₂ Y₁ Y₂ Y₃ : C}
    (f : X₁ ⟶ X₂) (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) :
    (f ⊗ₘ g₁) ≫ (X₂ ◁ g₂) = f ⊗ₘ (g₁ ≫ g₂) := by
  rw [tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← tensorHom_def]

private lemma tensor_comp_whiskerRight {X₁ X₂ X₃ Y₁ Y₂ : C}
    (f₁ : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) (f₂ : X₂ ⟶ X₃) :
    (f₁ ⊗ₘ g) ≫ (f₂ ▷ Y₂) = (f₁ ≫ f₂) ⊗ₘ g := by
  rw [tensorHom_def', Category.assoc, ← comp_whiskerRight, ← tensorHom_def']

end Helpers

-- ============================================================================
-- Section 1: Monoidal Category Structure on Monad.Algebra T.toMonad
-- ============================================================================

section AlgMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (T : Bimonad C)

private lemma δ_natural {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    T.oplax.δ X₁ X₂ ≫ (T.map f ⊗ₘ T.map g) = T.map (f ⊗ₘ g) ≫ T.oplax.δ Y₁ Y₂ := by
  rw [tensorHom_def, ← Category.assoc, T.oplax.δ_natural_left, Category.assoc,
    T.oplax.δ_natural_right, ← Category.assoc, ← T.toFunctor.map_comp, ← tensorHom_def]

private abbrev algTensorObj (M N : Monad.Algebra T.toMonad) : Monad.Algebra T.toMonad where
  A := M.A ⊗ N.A
  a := T.oplax.δ M.A N.A ≫ (M.a ⊗ₘ N.a)
  unit := by
    rw [← Category.assoc, T.η_tensor, tensorHom_comp_tensorHom, M.unit, N.unit]
    exact id_tensorHom_id M.A N.A
  assoc := by
    rw [← Category.assoc, T.μ_tensor, Category.assoc, Category.assoc,
      tensorHom_comp_tensorHom, M.assoc, N.assoc, ← tensorHom_comp_tensorHom,
      ← Category.assoc (T.oplax.δ (T.obj M.A) (T.obj N.A)), δ_natural,
      ← Category.assoc, ← Category.assoc, ← T.toFunctor.map_comp, Category.assoc]

private abbrev algTensorUnit : Monad.Algebra T.toMonad where
  A := 𝟙_ C
  a := T.oplax.η
  unit := T.η_unit
  assoc := T.μ_unit

private def algWhiskerLeft (M : Monad.Algebra T.toMonad)
    {N₁ N₂ : Monad.Algebra T.toMonad} (g : N₁ ⟶ N₂) :
    algTensorObj T M N₁ ⟶ algTensorObj T M N₂ where
  f := M.A ◁ g.f
  h := by
    dsimp [algTensorObj]
    rw [← Category.assoc, ← T.oplax.δ_natural_right, Category.assoc,
      whiskerLeft_comp_tensor, g.h, ← tensor_comp_whiskerLeft, Category.assoc]

private def algWhiskerRight {M₁ M₂ : Monad.Algebra T.toMonad} (f : M₁ ⟶ M₂)
    (N : Monad.Algebra T.toMonad) :
    algTensorObj T M₁ N ⟶ algTensorObj T M₂ N where
  f := f.f ▷ N.A
  h := by
    dsimp [algTensorObj]
    rw [← Category.assoc, ← T.oplax.δ_natural_left, Category.assoc,
      whiskerRight_comp_tensor, f.h, ← tensor_comp_whiskerRight, Category.assoc]

private def algTensorHom {M₁ M₂ N₁ N₂ : Monad.Algebra T.toMonad}
    (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    algTensorObj T M₁ N₁ ⟶ algTensorObj T M₂ N₂ where
  f := f.f ⊗ₘ g.f
  h := by
    dsimp [algTensorObj]
    rw [← Category.assoc, ← δ_natural, Category.assoc,
      tensorHom_comp_tensorHom, f.h, g.h, ← tensorHom_comp_tensorHom, Category.assoc]

private def algIsoOfInv {M N : Monad.Algebra T.toMonad}
    (e : M.A ≅ N.A) (hinv : T.map e.inv ≫ M.a = N.a ≫ e.inv) :
    M ≅ N where
  hom :=
    { f := e.hom
      h := by
        rw [← cancel_mono e.inv, Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id,
          ← hinv, ← Category.assoc, ← T.toFunctor.map_comp, e.hom_inv_id, T.toFunctor.map_id,
          Category.id_comp] }
  inv := { f := e.inv, h := hinv }
  hom_inv_id := by ext; exact e.hom_inv_id
  inv_hom_id := by ext; exact e.inv_hom_id

private noncomputable def algIsoOfHom {M N : Monad.Algebra T.toMonad}
    (f : M ⟶ N) [IsIso f.f] : M ≅ N where
  hom := f
  inv :=
    { f := inv f.f
      h := by
        rw [← cancel_mono f.f, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
          ← f.h, ← Category.assoc, ← T.toFunctor.map_comp, IsIso.inv_hom_id, T.toFunctor.map_id,
          Category.id_comp] }
  hom_inv_id := by ext; exact IsIso.hom_inv_id f.f
  inv_hom_id := by ext; exact IsIso.inv_hom_id f.f

private def algAssociator (M N K : Monad.Algebra T.toMonad) :
    algTensorObj T (algTensorObj T M N) K ≅ algTensorObj T M (algTensorObj T N K) :=
  algIsoOfInv T (α_ M.A N.A K.A) <| by
    dsimp [algTensorObj]
    have hassoc := T.oplax.oplax_associativity M.A N.A K.A
    have hinv :
        T.map (α_ M.A N.A K.A).inv ≫ T.oplax.δ (M.A ⊗ N.A) K.A ≫
          (T.oplax.δ M.A N.A ▷ T.obj K.A) =
        T.oplax.δ M.A (N.A ⊗ K.A) ≫ (T.obj M.A ◁ T.oplax.δ N.A K.A) ≫
          (α_ (T.obj M.A) (T.obj N.A) (T.obj K.A)).inv := by
      rw [← cancel_epi (T.map (α_ M.A N.A K.A).hom), ← Category.assoc, ← Category.assoc,
        ← T.toFunctor.map_comp, Iso.hom_inv_id, T.toFunctor.map_id, Category.id_comp]
      rw [← Category.assoc (T.map (α_ M.A N.A K.A).hom) (T.oplax.δ M.A (N.A ⊗ K.A))]
      rw [← Category.assoc (T.map (α_ M.A N.A K.A).hom ≫ T.oplax.δ M.A (N.A ⊗ K.A))]
      have h1 :
          T.map (α_ M.A N.A K.A).hom ≫ T.oplax.δ M.A (N.A ⊗ K.A) ≫
            (T.obj M.A ◁ T.oplax.δ N.A K.A) =
          T.oplax.δ (M.A ⊗ N.A) K.A ≫ (T.oplax.δ M.A N.A ▷ T.obj K.A) ≫
            (α_ (T.obj M.A) (T.obj N.A) (T.obj K.A)).hom := hassoc.symm
      rw [Category.assoc (T.map (α_ M.A N.A K.A).hom), h1]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    calc
      T.map (α_ M.A N.A K.A).inv ≫ T.oplax.δ (M.A ⊗ N.A) K.A ≫
          ((T.oplax.δ M.A N.A ≫ (M.a ⊗ₘ N.a)) ⊗ₘ K.a)
        = (T.map (α_ M.A N.A K.A).inv ≫ T.oplax.δ (M.A ⊗ N.A) K.A ≫
            (T.oplax.δ M.A N.A ▷ T.obj K.A)) ≫ ((M.a ⊗ₘ N.a) ⊗ₘ K.a) := by
          rw [← whiskerRight_comp_tensor, Category.assoc, Category.assoc]
      _ = T.oplax.δ M.A (N.A ⊗ K.A) ≫ (T.obj M.A ◁ T.oplax.δ N.A K.A) ≫
            (α_ (T.obj M.A) (T.obj N.A) (T.obj K.A)).inv ≫ ((M.a ⊗ₘ N.a) ⊗ₘ K.a) := by
          rw [hinv, Category.assoc, Category.assoc]
      _ = T.oplax.δ M.A (N.A ⊗ K.A) ≫ (T.obj M.A ◁ T.oplax.δ N.A K.A) ≫
            (M.a ⊗ₘ (N.a ⊗ₘ K.a)) ≫ (α_ M.A N.A K.A).inv := by
          simp only [associator_inv_naturality]
      _ = (T.oplax.δ M.A (N.A ⊗ K.A) ≫
            (M.a ⊗ₘ (T.oplax.δ N.A K.A ≫ (N.a ⊗ₘ K.a)))) ≫ (α_ M.A N.A K.A).inv := by
          rw [← Category.assoc (T.obj M.A ◁ T.oplax.δ N.A K.A), whiskerLeft_comp_tensor,
            Category.assoc]

private def algLeftUnitor (M : Monad.Algebra T.toMonad) :
    algTensorObj T (algTensorUnit T) M ≅ M :=
  algIsoOfInv T (λ_ M.A) <| by
    dsimp [algTensorObj, algTensorUnit]
    have hl := T.oplax.oplax_left_unitality M.A
    calc
      T.map (λ_ M.A).inv ≫ T.oplax.δ (𝟙_ C) M.A ≫ (T.oplax.η ⊗ₘ M.a)
        = (T.map (λ_ M.A).inv ≫ T.oplax.δ (𝟙_ C) M.A ≫ (T.oplax.η ▷ T.obj M.A)) ≫
            (𝟙_ C ◁ M.a) := by
          rw [tensorHom_def, Category.assoc, Category.assoc]
      _ = (λ_ (T.obj M.A)).inv ≫ (𝟙_ C ◁ M.a) := by rw [← hl]
      _ = M.a ≫ (λ_ M.A).inv := by rw [leftUnitor_inv_naturality]

private def algRightUnitor (M : Monad.Algebra T.toMonad) :
    algTensorObj T M (algTensorUnit T) ≅ M :=
  algIsoOfInv T (ρ_ M.A) <| by
    dsimp [algTensorObj, algTensorUnit]
    have hr := T.oplax.oplax_right_unitality M.A
    calc
      T.map (ρ_ M.A).inv ≫ T.oplax.δ M.A (𝟙_ C) ≫ (M.a ⊗ₘ T.oplax.η)
        = (T.map (ρ_ M.A).inv ≫ T.oplax.δ M.A (𝟙_ C) ≫ (T.obj M.A ◁ T.oplax.η)) ≫
            (M.a ▷ 𝟙_ C) := by
          rw [tensorHom_def', Category.assoc, Category.assoc]
      _ = (ρ_ (T.obj M.A)).inv ≫ (M.a ▷ 𝟙_ C) := by rw [← hr]
      _ = M.a ≫ (ρ_ M.A).inv := by rw [rightUnitor_inv_naturality]

local instance algMonoidalStruct : MonoidalCategoryStruct (Monad.Algebra T.toMonad) where
  tensorObj := algTensorObj T
  whiskerLeft := algWhiskerLeft T
  whiskerRight := algWhiskerRight T
  tensorHom := algTensorHom T
  tensorUnit := algTensorUnit T
  associator := algAssociator T
  leftUnitor := algLeftUnitor T
  rightUnitor := algRightUnitor T

local instance algMonoidalCategory : MonoidalCategory (Monad.Algebra T.toMonad) where
  tensorHom_def f g := by ext; exact tensorHom_def f.f g.f
  id_tensorHom_id M N := by ext; exact id_tensorHom_id M.A N.A
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    ext; exact tensorHom_comp_tensorHom f₁.f f₂.f g₁.f g₂.f
  whiskerLeft_id M N := by ext; exact whiskerLeft_id M.A N.A
  id_whiskerRight M N := by ext; exact id_whiskerRight M.A N.A
  associator_naturality f₁ f₂ f₃ := by
    ext; exact associator_naturality f₁.f f₂.f f₃.f
  leftUnitor_naturality f := by ext; exact leftUnitor_naturality f.f
  rightUnitor_naturality f := by ext; exact rightUnitor_naturality f.f
  pentagon M N K L := by ext; exact pentagon M.A N.A K.A L.A
  triangle M N := by ext; exact triangle M.A N.A

-- ============================================================================
-- Section 2: Category of YetterDrinfeld T and Equivalence with Center
-- ============================================================================

local instance ydCategory : Category.{v} (YetterDrinfeld T) where
  Hom := YetterDrinfeldHom
  id M :=
    { hom := 𝟙 M.alg
      comm := fun U => by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      comm := fun U => by
        change ((f.hom.f ≫ g.hom.f) ▷ U) ≫ _ = _
        rw [comp_whiskerRight, Category.assoc, g.comm U, ← Category.assoc, f.comm U,
          Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
        rfl }
  id_comp f := by cases f; congr 1; exact Category.id_comp _
  comp_id f := by cases f; congr 1; exact Category.comp_id _
  assoc f g h := by cases f; cases g; cases h; congr 1; exact Category.assoc _ _ _

private lemma ydHom_ext {M N : YetterDrinfeld T} {f g : YetterDrinfeldHom M N}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

private lemma yd_id_hom_f (M : YetterDrinfeld T) :
    (𝟙 M : M ⟶ M).hom.f = 𝟙 M.alg.A := rfl

private lemma yd_comp_hom_f {M N K : YetterDrinfeld T} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom.f = f.hom.f ≫ g.hom.f := rfl

private lemma eqToHom_yd_hom_f {M N : YetterDrinfeld T} (h : M = N) :
    (eqToHom h).hom.f = eqToHom (congrArg (fun X => X.alg.A) h) := by
  subst h; rfl

private lemma eqToHom_center_f_f {Z W : Center (Monad.Algebra T.toMonad)} (h : Z = W) :
    (eqToHom h).f.f = eqToHom (congrArg (fun X => X.1.A) h) := by
  subst h; rfl

private abbrev freeAlg (U : C) : Monad.Algebra T.toMonad where
  A := T.obj U
  a := T.μ.app U
  unit := T.left_unit U
  assoc := (T.assoc U).symm

private def freeAlgMap {U V : C} (f : U ⟶ V) : freeAlg T U ⟶ freeAlg T V where
  f := T.map f
  h := T.μ.naturality f

private def algActionHom (X : Monad.Algebra T.toMonad) : freeAlg T X.A ⟶ X where
  f := X.a
  h := X.assoc.symm

private def algMuHom (U : C) : freeAlg T (T.obj U) ⟶ freeAlg T U where
  f := T.μ.app U
  h := T.assoc U

-- Forward construction: YetterDrinfeld T -> Center (Monad.Algebra T.toMonad)

private def ydBetaHom (M : YetterDrinfeld T) (X : Monad.Algebra T.toMonad) :
    M.alg ⊗ X ⟶ X ⊗ M.alg where
  f := M.σ X.A ≫ (X.a ▷ M.alg.A)
  h := by
    change T.map (M.σ X.A ≫ (X.a ▷ M.alg.A)) ≫
        (T.oplax.δ X.A M.alg.A ≫ (X.a ⊗ₘ M.alg.a)) =
      (T.oplax.δ M.alg.A X.A ≫ (M.alg.a ⊗ₘ X.a)) ≫ M.σ X.A ≫ (X.a ▷ M.alg.A)
    calc
      T.map (M.σ X.A ≫ (X.a ▷ M.alg.A)) ≫ (T.oplax.δ X.A M.alg.A ≫ (X.a ⊗ₘ M.alg.a))
        = T.map (M.σ X.A) ≫ (T.map (X.a ▷ M.alg.A) ≫ T.oplax.δ X.A M.alg.A) ≫
            (X.a ⊗ₘ M.alg.a) := by
          rw [T.toFunctor.map_comp, Category.assoc, Category.assoc]
      _ = T.map (M.σ X.A) ≫ T.oplax.δ (T.obj X.A) M.alg.A ≫
            ((T.map X.a ▷ T.obj M.alg.A) ≫ (X.a ⊗ₘ M.alg.a)) := by
          rw [← T.oplax.δ_natural_left, Category.assoc]
      _ = T.map (M.σ X.A) ≫ T.oplax.δ (T.obj X.A) M.alg.A ≫
            ((T.map X.a ≫ X.a) ⊗ₘ M.alg.a) := by
          rw [whiskerRight_comp_tensor]
      _ = T.map (M.σ X.A) ≫ T.oplax.δ (T.obj X.A) M.alg.A ≫
            ((T.μ.app X.A ≫ X.a) ⊗ₘ M.alg.a) := by
          rw [← X.assoc]
      _ = (T.map (M.σ X.A) ≫ T.oplax.δ (T.obj X.A) M.alg.A ≫ (T.μ.app X.A ⊗ₘ M.alg.a)) ≫
            (X.a ▷ M.alg.A) := by
          rw [← tensor_comp_whiskerRight, Category.assoc, Category.assoc]
      _ = T.oplax.δ M.alg.A X.A ≫ (M.alg.a ▷ T.obj X.A) ≫
            M.σ (T.obj X.A) ≫ (T.μ.app X.A ▷ M.alg.A) ≫ (X.a ▷ M.alg.A) := by
          rw [M.yd_compat X.A]; simp only [Category.assoc]
      _ = T.oplax.δ M.alg.A X.A ≫ (M.alg.a ▷ T.obj X.A) ≫
            M.σ (T.obj X.A) ≫ ((T.map X.a ≫ X.a) ▷ M.alg.A) := by
          rw [← comp_whiskerRight, X.assoc]
      _ = T.oplax.δ M.alg.A X.A ≫ (M.alg.a ▷ T.obj X.A) ≫
            (M.σ (T.obj X.A) ≫ (T.map X.a ▷ M.alg.A)) ≫ (X.a ▷ M.alg.A) := by
          rw [comp_whiskerRight, Category.assoc]
      _ = T.oplax.δ M.alg.A X.A ≫ (M.alg.a ▷ T.obj X.A) ≫
            (M.alg.A ◁ X.a) ≫ M.σ X.A ≫ (X.a ▷ M.alg.A) := by
          rw [← M.σ_natural X.a, Category.assoc]
      _ = (T.oplax.δ M.alg.A X.A ≫ (M.alg.a ⊗ₘ X.a)) ≫ M.σ X.A ≫ (X.a ▷ M.alg.A) := by
          rw [← Category.assoc (M.alg.a ▷ T.obj X.A), ← tensorHom_def, Category.assoc]

private lemma ydBetaHom_natural (M : YetterDrinfeld T)
    {X Y : Monad.Algebra T.toMonad} (f : X ⟶ Y) :
    (M.alg ◁ f) ≫ ydBetaHom T M Y = ydBetaHom T M X ≫ (f ▷ M.alg) := by
  ext
  change (M.alg.A ◁ f.f) ≫ M.σ Y.A ≫ (Y.a ▷ M.alg.A) =
    (M.σ X.A ≫ (X.a ▷ M.alg.A)) ≫ (f.f ▷ M.alg.A)
  rw [← Category.assoc, M.σ_natural f.f, Category.assoc, Category.assoc,
    ← comp_whiskerRight, ← comp_whiskerRight, f.h]

private lemma ydBetaHom_isIso (M : YetterDrinfeld T) (X : Monad.Algebra T.toMonad) :
    IsIso (ydBetaHom T M X).f := by
  let βF : M.alg.A ⊗ T.obj X.A ⟶ T.obj X.A ⊗ M.alg.A := M.σ (T.obj X.A) ≫ (T.μ.app X.A ▷ M.alg.A)
  let βFT : M.alg.A ⊗ T.obj (T.obj X.A) ⟶ T.obj (T.obj X.A) ⊗ M.alg.A :=
    M.σ (T.obj (T.obj X.A)) ≫ (T.μ.app (T.obj X.A) ▷ M.alg.A)
  have hfreeX : IsIso βF := M.free_iso X.A
  have hfreeTX : IsIso βFT := M.free_iso (T.obj X.A)
  let τX : T.obj X.A ⊗ M.alg.A ⟶ M.alg.A ⊗ T.obj X.A := inv βF
  let τTX : T.obj (T.obj X.A) ⊗ M.alg.A ⟶ M.alg.A ⊗ T.obj (T.obj X.A) := inv βFT
  have hnat_a : (M.alg.A ◁ X.a) ≫ (M.σ X.A ≫ (X.a ▷ M.alg.A)) = βF ≫ (X.a ▷ M.alg.A) :=
    congrArg Monad.Algebra.Hom.f (ydBetaHom_natural T M (algActionHom T X))
  have hnat_Ta : (M.alg.A ◁ T.map X.a) ≫ βF = βFT ≫ (T.map X.a ▷ M.alg.A) :=
    congrArg Monad.Algebra.Hom.f (ydBetaHom_natural T M (freeAlgMap T X.a))
  have hnat_mu : (M.alg.A ◁ T.μ.app X.A) ≫ βF = βFT ≫ (T.μ.app X.A ▷ M.alg.A) :=
    congrArg Monad.Algebra.Hom.f (ydBetaHom_natural T M (algMuHom T X.A))
  have hτ_Ta : (T.map X.a ▷ M.alg.A) ≫ τX = τTX ≫ (M.alg.A ◁ T.map X.a) := by
    rw [← cancel_epi βFT, ← Category.assoc, ← hnat_Ta, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have hτ_mu : (T.μ.app X.A ▷ M.alg.A) ≫ τX = τTX ≫ (M.alg.A ◁ T.μ.app X.A) := by
    rw [← cancel_epi βFT, ← Category.assoc, ← hnat_mu, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have hσ_eq : M.σ X.A = (M.alg.A ◁ T.η.app X.A) ≫ βF := by
    change M.σ X.A = (M.alg.A ◁ T.η.app X.A) ≫ M.σ (T.obj X.A) ≫ (T.μ.app X.A ▷ M.alg.A)
    have hru : T.map (T.η.app X.A) ≫ T.μ.app X.A = 𝟙 (T.obj X.A) := T.right_unit X.A
    rw [← Category.assoc, M.σ_natural (T.η.app X.A), Category.assoc, ← comp_whiskerRight, hru]
    simp
  have hη_nat : X.a ≫ T.η.app X.A = T.η.app (T.obj X.A) ≫ T.map X.a :=
    T.η.naturality X.a
  refine ⟨⟨(T.η.app X.A ▷ M.alg.A) ≫ τX ≫ (M.alg.A ◁ X.a), ?_, ?_⟩⟩
  · change (M.σ X.A ≫ (X.a ▷ M.alg.A)) ≫ (T.η.app X.A ▷ M.alg.A) ≫ τX ≫ (M.alg.A ◁ X.a) =
      𝟙 (M.alg.A ⊗ X.A)
    calc
      (M.σ X.A ≫ (X.a ▷ M.alg.A)) ≫ (T.η.app X.A ▷ M.alg.A) ≫ τX ≫ (M.alg.A ◁ X.a)
        = M.σ X.A ≫ ((X.a ≫ T.η.app X.A) ▷ M.alg.A) ≫ τX ≫ (M.alg.A ◁ X.a) := by
          simp only [Category.assoc, comp_whiskerRight]
      _ = M.σ X.A ≫ (T.η.app (T.obj X.A) ▷ M.alg.A) ≫
            ((T.map X.a ▷ M.alg.A) ≫ τX) ≫ (M.alg.A ◁ X.a) := by
          rw [hη_nat, comp_whiskerRight]; simp only [Category.assoc]
      _ = M.σ X.A ≫ (T.η.app (T.obj X.A) ▷ M.alg.A) ≫
            τTX ≫ (M.alg.A ◁ (T.map X.a ≫ X.a)) := by
          rw [hτ_Ta, Category.assoc, MonoidalCategory.whiskerLeft_comp]
      _ = M.σ X.A ≫ (T.η.app (T.obj X.A) ▷ M.alg.A) ≫
            τTX ≫ (M.alg.A ◁ T.μ.app X.A) ≫ (M.alg.A ◁ X.a) := by
          rw [← X.assoc, MonoidalCategory.whiskerLeft_comp]
      _ = M.σ X.A ≫ (T.η.app (T.obj X.A) ▷ M.alg.A) ≫
            (T.μ.app X.A ▷ M.alg.A) ≫ τX ≫ (M.alg.A ◁ X.a) := by
          rw [← Category.assoc τTX, ← hτ_mu, Category.assoc]
      _ = M.σ X.A ≫ ((T.η.app (T.obj X.A) ≫ T.μ.app X.A) ▷ M.alg.A) ≫
            τX ≫ (M.alg.A ◁ X.a) := by
          rw [comp_whiskerRight]; simp only [Category.assoc]
      _ = (M.alg.A ◁ T.η.app X.A) ≫ (βF ≫ τX) ≫ (M.alg.A ◁ X.a) := by
          have hlu : T.η.app (T.obj X.A) ≫ T.μ.app X.A = 𝟙 (T.obj X.A) := T.left_unit X.A
          rw [hlu, hσ_eq]; simp
      _ = M.alg.A ◁ (T.η.app X.A ≫ X.a) := by
          rw [IsIso.hom_inv_id, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp]
      _ = 𝟙 (M.alg.A ⊗ X.A) := by
          have hu : T.η.app X.A ≫ X.a = 𝟙 X.A := X.unit
          rw [hu]; simp
  · change ((T.η.app X.A ▷ M.alg.A) ≫ τX ≫ (M.alg.A ◁ X.a)) ≫
        (M.σ X.A ≫ (X.a ▷ M.alg.A)) = 𝟙 (X.A ⊗ M.alg.A)
    calc
      ((T.η.app X.A ▷ M.alg.A) ≫ τX ≫ (M.alg.A ◁ X.a)) ≫ (M.σ X.A ≫ (X.a ▷ M.alg.A))
        = (T.η.app X.A ▷ M.alg.A) ≫ (τX ≫ βF) ≫ (X.a ▷ M.alg.A) := by
          rw [Category.assoc, Category.assoc, Category.assoc, hnat_a, ← Category.assoc τX]
      _ = (T.η.app X.A ≫ X.a) ▷ M.alg.A := by
          rw [IsIso.inv_hom_id, Category.id_comp, comp_whiskerRight]
      _ = 𝟙 (X.A ⊗ M.alg.A) := by
          have hu : T.η.app X.A ≫ X.a = 𝟙 X.A := X.unit
          rw [hu]; simp

private noncomputable abbrev ydToCenterObj (M : YetterDrinfeld T) :
    Center (Monad.Algebra T.toMonad) :=
  ⟨M.alg,
    { β := fun X =>
        haveI := ydBetaHom_isIso T M X
        algIsoOfHom T (ydBetaHom T M X)
      monoidal := fun X Y => by
        ext
        change M.σ (X.A ⊗ Y.A) ≫ ((T.oplax.δ X.A Y.A ≫ (X.a ⊗ₘ Y.a)) ▷ M.alg.A) =
          (α_ M.alg.A X.A Y.A).inv ≫
            ((M.σ X.A ≫ (X.a ▷ M.alg.A)) ▷ Y.A) ≫
            (α_ X.A M.alg.A Y.A).hom ≫
            (X.A ◁ (M.σ Y.A ≫ (Y.a ▷ M.alg.A))) ≫
            (α_ X.A Y.A M.alg.A).inv
        rw [comp_whiskerRight, ← Category.assoc, M.σ_monoidal X.A Y.A]
        simp only [Category.assoc]
        congr 1
        rw [comp_whiskerRight, Category.assoc]
        congr 1
        have hstep1 :
            (α_ (T.obj X.A) (T.obj Y.A) M.alg.A).inv ≫ ((X.a ⊗ₘ Y.a) ▷ M.alg.A) =
              (X.a ⊗ₘ (Y.a ▷ M.alg.A)) ≫ (α_ X.A Y.A M.alg.A).inv := by
          rw [tensorHom_def, comp_whiskerRight, ← Category.assoc,
            ← associator_inv_naturality_left, Category.assoc,
            ← associator_inv_naturality_middle, ← Category.assoc, ← tensorHom_def]
        have hstep2 :
            (T.obj X.A ◁ M.σ Y.A) ≫ (X.a ⊗ₘ (Y.a ▷ M.alg.A)) =
              (X.a ▷ (M.alg.A ⊗ Y.A)) ≫ (X.A ◁ (M.σ Y.A ≫ (Y.a ▷ M.alg.A))) := by
          rw [whiskerLeft_comp_tensor, tensorHom_def, MonoidalCategory.whiskerLeft_comp]
        rw [hstep1, ← Category.assoc (T.obj X.A ◁ M.σ Y.A), hstep2,
          ← Category.assoc (α_ (T.obj X.A) M.alg.A Y.A).hom,
          ← Category.assoc (α_ (T.obj X.A) M.alg.A Y.A).hom,
          ← associator_naturality_left]
        simp only [Category.assoc]
      naturality := fun f => ydBetaHom_natural T M f }⟩

private def ydToCenterMap {M N : YetterDrinfeld T} (f : YetterDrinfeldHom M N) :
    ydToCenterObj T M ⟶ ydToCenterObj T N where
  f := f.hom
  comm := fun X => by
    ext
    change (f.hom.f ▷ X.A) ≫ N.σ X.A ≫ (X.a ▷ N.alg.A) =
      (M.σ X.A ≫ (X.a ▷ M.alg.A)) ≫ (X.A ◁ f.hom.f)
    rw [← Category.assoc, f.comm X.A, Category.assoc, Category.assoc, whisker_exchange]

-- Backward construction: Center (Monad.Algebra T.toMonad) -> YetterDrinfeld T

private abbrev centerToYDObj (Z : Center (Monad.Algebra T.toMonad)) : YetterDrinfeld T :=
    { alg := Z.1
      σ := fun U => (Z.1.A ◁ T.η.app U) ≫ (Z.2.β (freeAlg T U)).hom.f
      σ_natural := fun {U V} f => by
        have hnat : (Z.1.A ◁ T.map f) ≫ (Z.2.β (freeAlg T V)).hom.f =
            (Z.2.β (freeAlg T U)).hom.f ≫ (T.map f ▷ Z.1.A) :=
          congrArg Monad.Algebra.Hom.f (Z.2.naturality (freeAlgMap T f))
        have hη : f ≫ T.η.app V = T.η.app U ≫ T.map f := T.η.naturality f
        calc
          (Z.1.A ◁ f) ≫ (Z.1.A ◁ T.η.app V) ≫ (Z.2.β (freeAlg T V)).hom.f
            = (Z.1.A ◁ (f ≫ T.η.app V)) ≫ (Z.2.β (freeAlg T V)).hom.f := by
              rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
          _ = (Z.1.A ◁ T.η.app U) ≫ (Z.1.A ◁ T.map f) ≫ (Z.2.β (freeAlg T V)).hom.f := by
              rw [hη, MonoidalCategory.whiskerLeft_comp, Category.assoc]
          _ = ((Z.1.A ◁ T.η.app U) ≫ (Z.2.β (freeAlg T U)).hom.f) ≫ (T.map f ▷ Z.1.A) := by
              rw [hnat, Category.assoc]
      σ_monoidal := fun U V => by
        let hδ : freeAlg T (U ⊗ V) ⟶ freeAlg T U ⊗ freeAlg T V :=
          { f := T.oplax.δ U V
            h := (T.μ_tensor U V).symm }
        have hnatδ : (Z.1.A ◁ T.oplax.δ U V) ≫ (Z.2.β (freeAlg T U ⊗ freeAlg T V)).hom.f =
            (Z.2.β (freeAlg T (U ⊗ V))).hom.f ≫ (T.oplax.δ U V ▷ Z.1.A) := by
          have h := congrArg Monad.Algebra.Hom.f (Z.2.naturality hδ)
          have hL : (Z.1 ◁ hδ).f = Z.1.A ◁ T.oplax.δ U V := rfl
          have hR : (hδ ▷ Z.1).f = T.oplax.δ U V ▷ Z.1.A := rfl
          rw [Monad.Algebra.comp_f, Monad.Algebra.comp_f, hL, hR] at h
          exact h
        have hmon : (Z.2.β (freeAlg T U ⊗ freeAlg T V)).hom.f =
            (α_ Z.1.A (T.obj U) (T.obj V)).inv ≫
              ((Z.2.β (freeAlg T U)).hom.f ▷ T.obj V) ≫
              (α_ (T.obj U) Z.1.A (T.obj V)).hom ≫
              (T.obj U ◁ (Z.2.β (freeAlg T V)).hom.f) ≫
              (α_ (T.obj U) (T.obj V) Z.1.A).inv :=
          congrArg Monad.Algebra.Hom.f (Z.2.monoidal (freeAlg T U) (freeAlg T V))
        calc
          ((Z.1.A ◁ T.η.app (U ⊗ V)) ≫ (Z.2.β (freeAlg T (U ⊗ V))).hom.f) ≫
              (T.oplax.δ U V ▷ Z.1.A)
            = (Z.1.A ◁ (T.η.app (U ⊗ V) ≫ T.oplax.δ U V)) ≫
                (Z.2.β (freeAlg T U ⊗ freeAlg T V)).hom.f := by
              rw [Category.assoc, ← hnatδ, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
          _ = (Z.1.A ◁ (T.η.app U ⊗ₘ T.η.app V)) ≫
                (α_ Z.1.A (T.obj U) (T.obj V)).inv ≫
                ((Z.2.β (freeAlg T U)).hom.f ▷ T.obj V) ≫
                (α_ (T.obj U) Z.1.A (T.obj V)).hom ≫
                (T.obj U ◁ (Z.2.β (freeAlg T V)).hom.f) ≫
                (α_ (T.obj U) (T.obj V) Z.1.A).inv := by
              rw [T.η_tensor U V, hmon]
          _ = (α_ Z.1.A U V).inv ≫
                (((Z.1.A ◁ T.η.app U) ≫ (Z.2.β (freeAlg T U)).hom.f) ▷ V) ≫
                (α_ (T.obj U) Z.1.A V).hom ≫
                (T.obj U ◁ ((Z.1.A ◁ T.η.app V) ≫ (Z.2.β (freeAlg T V)).hom.f)) ≫
                (α_ (T.obj U) (T.obj V) Z.1.A).inv := by
              have h1 : (Z.1.A ◁ T.obj U ◁ T.η.app V) ≫ (α_ Z.1.A (T.obj U) (T.obj V)).inv =
                  (α_ Z.1.A (T.obj U) V).inv ≫ ((Z.1.A ⊗ T.obj U) ◁ T.η.app V) :=
                associator_inv_naturality_right Z.1.A (T.obj U) (T.η.app V)
              have h2 : (Z.1.A ◁ (T.η.app U ▷ V)) ≫ (α_ Z.1.A (T.obj U) V).inv =
                  (α_ Z.1.A U V).inv ≫ ((Z.1.A ◁ T.η.app U) ▷ V) :=
                associator_inv_naturality_middle Z.1.A (T.η.app U) V
              have h3 : ((Z.1.A ⊗ T.obj U) ◁ T.η.app V) ≫ ((Z.2.β (freeAlg T U)).hom.f ▷ T.obj V) =
                  ((Z.2.β (freeAlg T U)).hom.f ▷ V) ≫ ((T.obj U ⊗ Z.1.A) ◁ T.η.app V) :=
                whisker_exchange (Z.2.β (freeAlg T U)).hom.f (T.η.app V)
              have h4 : ((T.obj U ⊗ Z.1.A) ◁ T.η.app V) ≫ (α_ (T.obj U) Z.1.A (T.obj V)).hom =
                  (α_ (T.obj U) Z.1.A V).hom ≫ (T.obj U ◁ (Z.1.A ◁ T.η.app V)) :=
                associator_naturality_right (T.obj U) Z.1.A (T.η.app V)
              calc
                (Z.1.A ◁ (T.η.app U ⊗ₘ T.η.app V)) ≫ (α_ Z.1.A (T.obj U) (T.obj V)).inv ≫
                    ((Z.2.β (freeAlg T U)).hom.f ▷ T.obj V) ≫ (α_ (T.obj U) Z.1.A (T.obj V)).hom ≫
                    (T.obj U ◁ (Z.2.β (freeAlg T V)).hom.f) ≫ (α_ (T.obj U) (T.obj V) Z.1.A).inv
                  = (Z.1.A ◁ (T.η.app U ▷ V)) ≫
                      ((Z.1.A ◁ T.obj U ◁ T.η.app V) ≫ (α_ Z.1.A (T.obj U) (T.obj V)).inv) ≫
                      ((Z.2.β (freeAlg T U)).hom.f ▷ T.obj V) ≫ (α_ (T.obj U) Z.1.A (T.obj V)).hom ≫
                      (T.obj U ◁ (Z.2.β (freeAlg T V)).hom.f) ≫ (α_ (T.obj U) (T.obj V) Z.1.A).inv := by
                    rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp]; simp only [Category.assoc]; rfl
                _ = ((Z.1.A ◁ (T.η.app U ▷ V)) ≫ (α_ Z.1.A (T.obj U) V).inv) ≫
                      (((Z.1.A ⊗ T.obj U) ◁ T.η.app V) ≫ ((Z.2.β (freeAlg T U)).hom.f ▷ T.obj V)) ≫
                      (α_ (T.obj U) Z.1.A (T.obj V)).hom ≫
                      (T.obj U ◁ (Z.2.β (freeAlg T V)).hom.f) ≫ (α_ (T.obj U) (T.obj V) Z.1.A).inv := by
                    rw [h1]; simp only [Category.assoc]
                _ = (α_ Z.1.A U V).inv ≫ ((Z.1.A ◁ T.η.app U) ▷ V) ≫
                      ((Z.2.β (freeAlg T U)).hom.f ▷ V) ≫
                      (((T.obj U ⊗ Z.1.A) ◁ T.η.app V) ≫ (α_ (T.obj U) Z.1.A (T.obj V)).hom) ≫
                      (T.obj U ◁ (Z.2.β (freeAlg T V)).hom.f) ≫ (α_ (T.obj U) (T.obj V) Z.1.A).inv := by
                    rw [h2, h3]; simp only [Category.assoc]
                _ = (α_ Z.1.A U V).inv ≫
                      (((Z.1.A ◁ T.η.app U) ≫ (Z.2.β (freeAlg T U)).hom.f) ▷ V) ≫
                      (α_ (T.obj U) Z.1.A V).hom ≫
                      (T.obj U ◁ ((Z.1.A ◁ T.η.app V) ≫ (Z.2.β (freeAlg T V)).hom.f)) ≫
                      (α_ (T.obj U) (T.obj V) Z.1.A).inv := by
                    rw [h4]
                    simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
      yd_compat := fun U => by
        have halg : T.map (Z.2.β (freeAlg T U)).hom.f ≫
            (T.oplax.δ (T.obj U) Z.1.A ≫ (T.μ.app U ⊗ₘ Z.1.a)) =
            (T.oplax.δ Z.1.A (T.obj U) ≫ (Z.1.a ⊗ₘ T.μ.app U)) ≫
              (Z.2.β (freeAlg T U)).hom.f := (Z.2.β (freeAlg T U)).hom.h
        have hβF :
            (Z.1.A ◁ T.η.app (T.obj U)) ≫ (Z.2.β (freeAlg T (T.obj U))).hom.f ≫
              (T.μ.app U ▷ Z.1.A) = (Z.2.β (freeAlg T U)).hom.f := by
          have hnat : (Z.1.A ◁ T.μ.app U) ≫ (Z.2.β (freeAlg T U)).hom.f =
              (Z.2.β (freeAlg T (T.obj U))).hom.f ≫ (T.μ.app U ▷ Z.1.A) :=
            congrArg Monad.Algebra.Hom.f (Z.2.naturality (algMuHom T U))
          have hlu : T.η.app (T.obj U) ≫ T.μ.app U = 𝟙 (T.obj U) := T.left_unit U
          rw [← hnat, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hlu]; simp
        calc
          T.map ((Z.1.A ◁ T.η.app U) ≫ (Z.2.β (freeAlg T U)).hom.f) ≫
              T.oplax.δ (T.obj U) Z.1.A ≫ (T.μ.app U ⊗ₘ Z.1.a)
            = T.map (Z.1.A ◁ T.η.app U) ≫ (T.oplax.δ Z.1.A (T.obj U) ≫ (Z.1.a ⊗ₘ T.μ.app U)) ≫
                (Z.2.β (freeAlg T U)).hom.f := by
              rw [T.toFunctor.map_comp, Category.assoc, halg]
          _ = T.oplax.δ Z.1.A U ≫
                ((T.obj Z.1.A ◁ T.map (T.η.app U)) ≫ (Z.1.a ⊗ₘ T.μ.app U)) ≫
                (Z.2.β (freeAlg T U)).hom.f := by
              rw [← Category.assoc, ← Category.assoc, ← T.oplax.δ_natural_right]
              simp only [Category.assoc]; rfl
          _ = T.oplax.δ Z.1.A U ≫ (Z.1.a ▷ T.obj U) ≫ (Z.2.β (freeAlg T U)).hom.f := by
              have hru : T.map (T.η.app U) ≫ T.μ.app U = 𝟙 (T.obj U) := T.right_unit U
              rw [whiskerLeft_comp_tensor, hru, tensorHom_id]
          _ = T.oplax.δ Z.1.A U ≫ (Z.1.a ▷ T.obj U) ≫
                ((Z.1.A ◁ T.η.app (T.obj U)) ≫ (Z.2.β (freeAlg T (T.obj U))).hom.f) ≫
                (T.μ.app U ▷ Z.1.A) := by
              rw [Category.assoc, hβF]
      free_iso := fun U => by
        have hnat : (Z.1.A ◁ T.μ.app U) ≫ (Z.2.β (freeAlg T U)).hom.f =
            (Z.2.β (freeAlg T (T.obj U))).hom.f ≫ (T.μ.app U ▷ Z.1.A) :=
          congrArg Monad.Algebra.Hom.f (Z.2.naturality (algMuHom T U))
        have hlu : T.η.app (T.obj U) ≫ T.μ.app U = 𝟙 (T.obj U) := T.left_unit U
        have heq :
            ((Z.1.A ◁ T.η.app (T.obj U)) ≫ (Z.2.β (freeAlg T (T.obj U))).hom.f) ≫
              (T.μ.app U ▷ Z.1.A) = (Z.2.β (freeAlg T U)).hom.f := by
          rw [Category.assoc, ← hnat, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hlu]; simp
        change IsIso (((Z.1.A ◁ T.η.app (T.obj U)) ≫ (Z.2.β (freeAlg T (T.obj U))).hom.f) ≫
          (T.μ.app U ▷ Z.1.A))
        rw [heq]
        exact ⟨⟨(Z.2.β (freeAlg T U)).inv.f,
          congrArg Monad.Algebra.Hom.f (Z.2.β (freeAlg T U)).hom_inv_id,
          congrArg Monad.Algebra.Hom.f (Z.2.β (freeAlg T U)).inv_hom_id⟩⟩ }

private def centerToYDMap {Z W : Center (Monad.Algebra T.toMonad)} (f : Z ⟶ W) :
    YetterDrinfeldHom (centerToYDObj T Z) (centerToYDObj T W) :=
  match Z, W, f with
  | ⟨algZ, hbZ⟩, ⟨algW, hbW⟩, ⟨ff, hcomm⟩ =>
    { hom := ff
      comm := fun U => by
        have hc : (ff.f ▷ T.obj U) ≫ (hbW.β (freeAlg T U)).hom.f =
            (hbZ.β (freeAlg T U)).hom.f ≫ (T.obj U ◁ ff.f) :=
          congrArg Monad.Algebra.Hom.f (hcomm (freeAlg T U))
        change (ff.f ▷ U) ≫ (algW.A ◁ T.η.app U) ≫ (hbW.β (freeAlg T U)).hom.f =
          ((algZ.A ◁ T.η.app U) ≫ (hbZ.β (freeAlg T U)).hom.f) ≫ (T.obj U ◁ ff.f)
        dsimp only [Functor.id_obj]
        rw [← Category.assoc, ← whisker_exchange, Category.assoc, hc, Category.assoc] }

-- Strict inverse identities on objects

private lemma centerToYDObj_ydToCenterObj (M : YetterDrinfeld T) :
    centerToYDObj T (ydToCenterObj T M) = M := by
  cases M with
  | mk alg σ σ_nat σ_mon yd_c free_i =>
    dsimp [centerToYDObj, ydToCenterObj, ydBetaHom, algIsoOfHom]
    congr 1
    funext U
    change (alg.A ◁ T.η.app U) ≫ σ (T.obj U) ≫ (T.μ.app U ▷ alg.A) = σ U
    have hru : T.map (T.η.app U) ≫ T.μ.app U = 𝟙 (T.obj U) := T.right_unit U
    rw [← Category.assoc, σ_nat (T.η.app U), Category.assoc, ← comp_whiskerRight, hru]
    simp

private lemma ydToCenterObj_centerToYDObj (Z : Center (Monad.Algebra T.toMonad)) :
    ydToCenterObj T (centerToYDObj T Z) = Z := by
  cases Z with
  | mk alg hb =>
    cases hb with
    | mk β mon nat =>
      dsimp [ydToCenterObj, centerToYDObj]
      congr 1
      have hβ : ∀ X : Monad.Algebra T.toMonad,
          (haveI := ydBetaHom_isIso T (centerToYDObj T ⟨alg, ⟨β, mon, nat⟩⟩) X
           algIsoOfHom T (ydBetaHom T (centerToYDObj T ⟨alg, ⟨β, mon, nat⟩⟩) X)) = β X := by
        intro X
        ext
        have hnat : (alg.A ◁ X.a) ≫ (β X).hom.f = (β (freeAlg T X.A)).hom.f ≫ (X.a ▷ alg.A) :=
          congrArg Monad.Algebra.Hom.f (nat (algActionHom T X))
        have hu : T.η.app X.A ≫ X.a = 𝟙 X.A := X.unit
        change ((alg.A ◁ T.η.app X.A) ≫ (β (freeAlg T X.A)).hom.f) ≫ (X.a ▷ alg.A) =
          (β X).hom.f
        rw [Category.assoc, ← hnat, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hu]; simp
      congr 1
      funext X
      exact hβ X

-- Functors and Equivalence

private noncomputable def ydToCenterFunctor :
    YetterDrinfeld T ⥤ Center (Monad.Algebra T.toMonad) where
  obj := ydToCenterObj T
  map := ydToCenterMap T
  map_id _ := rfl
  map_comp _ _ := rfl

private def centerToYDFunctor :
    Center (Monad.Algebra T.toMonad) ⥤ YetterDrinfeld T where
  obj := centerToYDObj T
  map := centerToYDMap T
  map_id Z := by cases Z; rfl
  map_comp f g := by cases f; cases g; rfl

private lemma centerToYDMap_hom_f {Z W : Center (Monad.Algebra T.toMonad)} (f : Z ⟶ W) :
    (centerToYDMap T f).hom.f = f.f.f := by
  cases Z; cases W; cases f; rfl

private lemma ydToCenterMap_f_f {M N : YetterDrinfeld T} (f : M ⟶ N) :
    (ydToCenterMap T f).f.f = f.hom.f := rfl

private lemma eqToHom_cyd_f (M : YetterDrinfeld T) :
    (eqToHom (centerToYDObj_ydToCenterObj T M)).hom.f = 𝟙 M.alg.A := by
  rw [eqToHom_yd_hom_f]; rfl

private lemma eqToHom_cyd_symm_f (M : YetterDrinfeld T) :
    (eqToHom (centerToYDObj_ydToCenterObj T M).symm).hom.f = 𝟙 M.alg.A := by
  rw [eqToHom_yd_hom_f]; rfl

private lemma eqToHom_ydc_f (Z : Center (Monad.Algebra T.toMonad)) :
    (eqToHom (ydToCenterObj_centerToYDObj T Z)).f.f = 𝟙 Z.1.A := by
  rw [eqToHom_center_f_f]; rfl

private lemma eqToHom_ydc_tensor_f (M N : YetterDrinfeld T) :
    (eqToHom (ydToCenterObj_centerToYDObj T (ydToCenterObj T M ⊗ ydToCenterObj T N))).f.f =
      𝟙 (M.alg.A ⊗ N.alg.A) := by
  rw [eqToHom_center_f_f]; rfl

private lemma eqToHom_ydc_tensor_symm_f (M N : YetterDrinfeld T) :
    (eqToHom (ydToCenterObj_centerToYDObj T (ydToCenterObj T M ⊗ ydToCenterObj T N)).symm).f.f =
      𝟙 (M.alg.A ⊗ N.alg.A) := by
  rw [eqToHom_center_f_f]; rfl

private lemma eqToHom_ydc_unit_f :
    (eqToHom (ydToCenterObj_centerToYDObj T (𝟙_ (Center (Monad.Algebra T.toMonad))))).f.f =
      𝟙 (𝟙_ C) := by
  rw [eqToHom_center_f_f]; rfl

private lemma eqToHom_ydc_unit_symm_f :
    (eqToHom (ydToCenterObj_centerToYDObj T (𝟙_ (Center (Monad.Algebra T.toMonad)))).symm).f.f =
      𝟙 (𝟙_ C) := by
  rw [eqToHom_center_f_f]; rfl

private noncomputable def ydEquivCenter :
    YetterDrinfeld T ≌ Center (Monad.Algebra T.toMonad) where
  functor := ydToCenterFunctor T
  inverse := centerToYDFunctor T
  unitIso := NatIso.ofComponents
    (fun M => eqToIso (centerToYDObj_ydToCenterObj T M).symm)
    (fun {M N} f => by
      apply ydHom_ext; ext
      simp [ydToCenterFunctor, centerToYDFunctor, yd_comp_hom_f, centerToYDMap_hom_f,
        ydToCenterMap_f_f, eqToHom_cyd_symm_f])
  counitIso := NatIso.ofComponents
    (fun Z => eqToIso (ydToCenterObj_centerToYDObj T Z))
    (fun {Z W} f => by
      ext
      simp [ydToCenterFunctor, centerToYDFunctor, centerToYDMap_hom_f,
        ydToCenterMap_f_f, eqToHom_ydc_f])
  functor_unitIso_comp M := by
    ext
    change (ydToCenterMap T (eqToHom (centerToYDObj_ydToCenterObj T M).symm)).f.f ≫
        (eqToHom (ydToCenterObj_centerToYDObj T (ydToCenterObj T M))).f.f = 𝟙 M.alg.A
    rw [ydToCenterMap_f_f, eqToHom_cyd_symm_f, eqToHom_ydc_f, Category.id_comp]

-- ============================================================================
-- Section 3: Braided Monoidal Structure on YetterDrinfeld T & Functor.Braided
-- ============================================================================

noncomputable local instance ydMonoidalStruct : MonoidalCategoryStruct (YetterDrinfeld T) where
  tensorObj M N := centerToYDObj T (ydToCenterObj T M ⊗ ydToCenterObj T N)
  whiskerLeft M {_ _} g := centerToYDMap T (ydToCenterObj T M ◁ ydToCenterMap T g)
  whiskerRight {_ _} f N := centerToYDMap T (ydToCenterMap T f ▷ ydToCenterObj T N)
  tensorHom f g := centerToYDMap T (ydToCenterMap T f ⊗ₘ ydToCenterMap T g)
  tensorUnit := centerToYDObj T (𝟙_ (Center (Monad.Algebra T.toMonad)))
  associator M N K :=
    { hom := centerToYDMap T
        ((eqToIso (ydToCenterObj_centerToYDObj T _)).hom ▷ ydToCenterObj T K ≫
          (α_ (ydToCenterObj T M) (ydToCenterObj T N) (ydToCenterObj T K)).hom ≫
          ydToCenterObj T M ◁ (eqToIso (ydToCenterObj_centerToYDObj T _)).inv)
      inv := centerToYDMap T
        (ydToCenterObj T M ◁ (eqToIso (ydToCenterObj_centerToYDObj T _)).hom ≫
          (α_ (ydToCenterObj T M) (ydToCenterObj T N) (ydToCenterObj T K)).inv ≫
          (eqToIso (ydToCenterObj_centerToYDObj T _)).inv ▷ ydToCenterObj T K)
      hom_inv_id := by
        change (centerToYDFunctor T).map _ ≫ (centerToYDFunctor T).map _ = 𝟙 _
        rw [← Functor.map_comp]
        simp
      inv_hom_id := by
        change (centerToYDFunctor T).map _ ≫ (centerToYDFunctor T).map _ = 𝟙 _
        rw [← Functor.map_comp]
        simp }
  leftUnitor M :=
    { hom := centerToYDMap T
        ((eqToIso (ydToCenterObj_centerToYDObj T _)).hom ▷ ydToCenterObj T M ≫
          (λ_ (ydToCenterObj T M)).hom) ≫
          (eqToIso (centerToYDObj_ydToCenterObj T M)).hom
      inv := (eqToIso (centerToYDObj_ydToCenterObj T M)).inv ≫
        centerToYDMap T
          ((λ_ (ydToCenterObj T M)).inv ≫
            (eqToIso (ydToCenterObj_centerToYDObj T _)).inv ▷ ydToCenterObj T M)
      hom_inv_id := by
        rw [Category.assoc, ← Category.assoc (eqToIso (centerToYDObj_ydToCenterObj T M)).hom,
          Iso.hom_inv_id, Category.id_comp]
        change (centerToYDFunctor T).map _ ≫ (centerToYDFunctor T).map _ = 𝟙 _
        rw [← Functor.map_comp]
        simp
      inv_hom_id := by
        have hmid :
            (centerToYDFunctor T).map
                ((λ_ (ydToCenterObj T M)).inv ≫
                  (eqToIso (ydToCenterObj_centerToYDObj T _)).inv ▷ ydToCenterObj T M) ≫
              (centerToYDFunctor T).map
                ((eqToIso (ydToCenterObj_centerToYDObj T _)).hom ▷ ydToCenterObj T M ≫
                  (λ_ (ydToCenterObj T M)).hom) = 𝟙 _ := by
          rw [← Functor.map_comp]
          simp
        rw [Category.assoc]
        change (eqToIso (centerToYDObj_ydToCenterObj T M)).inv ≫
          (centerToYDFunctor T).map _ ≫ (centerToYDFunctor T).map _ ≫
          (eqToIso (centerToYDObj_ydToCenterObj T M)).hom = 𝟙 _
        erw [← Category.assoc ((centerToYDFunctor T).map _), hmid, Category.id_comp, Iso.inv_hom_id] }
  rightUnitor M :=
    { hom := centerToYDMap T
        (ydToCenterObj T M ◁ (eqToIso (ydToCenterObj_centerToYDObj T _)).hom ≫
          (ρ_ (ydToCenterObj T M)).hom) ≫
          (eqToIso (centerToYDObj_ydToCenterObj T M)).hom
      inv := (eqToIso (centerToYDObj_ydToCenterObj T M)).inv ≫
        centerToYDMap T
          ((ρ_ (ydToCenterObj T M)).inv ≫
            ydToCenterObj T M ◁ (eqToIso (ydToCenterObj_centerToYDObj T _)).inv)
      hom_inv_id := by
        rw [Category.assoc, ← Category.assoc (eqToIso (centerToYDObj_ydToCenterObj T M)).hom,
          Iso.hom_inv_id, Category.id_comp]
        change (centerToYDFunctor T).map _ ≫ (centerToYDFunctor T).map _ = 𝟙 _
        rw [← Functor.map_comp]
        simp
      inv_hom_id := by
        have hmid :
            (centerToYDFunctor T).map
                ((ρ_ (ydToCenterObj T M)).inv ≫
                  ydToCenterObj T M ◁ (eqToIso (ydToCenterObj_centerToYDObj T _)).inv) ≫
              (centerToYDFunctor T).map
                (ydToCenterObj T M ◁ (eqToIso (ydToCenterObj_centerToYDObj T _)).hom ≫
                  (ρ_ (ydToCenterObj T M)).hom) = 𝟙 _ := by
          rw [← Functor.map_comp]
          simp
        rw [Category.assoc]
        change (eqToIso (centerToYDObj_ydToCenterObj T M)).inv ≫
          (centerToYDFunctor T).map _ ≫ (centerToYDFunctor T).map _ ≫
          (eqToIso (centerToYDObj_ydToCenterObj T M)).hom = 𝟙 _
        erw [← Category.assoc ((centerToYDFunctor T).map _), hmid, Category.id_comp, Iso.inv_hom_id] }

private lemma yd_whiskerLeft_hom_f (M : YetterDrinfeld T) {N₁ N₂ : YetterDrinfeld T}
    (g : N₁ ⟶ N₂) : (M ◁ g).hom.f = M.alg.A ◁ g.hom.f := by
  change (centerToYDMap T (ydToCenterObj T M ◁ ydToCenterMap T g)).hom.f = _
  rw [centerToYDMap_hom_f]; rfl

private lemma yd_whiskerRight_hom_f {M₁ M₂ : YetterDrinfeld T} (f : M₁ ⟶ M₂)
    (N : YetterDrinfeld T) : (f ▷ N).hom.f = f.hom.f ▷ N.alg.A := by
  change (centerToYDMap T (ydToCenterMap T f ▷ ydToCenterObj T N)).hom.f = _
  rw [centerToYDMap_hom_f]; rfl

private lemma yd_tensorHom_hom_f {M₁ M₂ N₁ N₂ : YetterDrinfeld T}
    (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) : (f ⊗ₘ g).hom.f = f.hom.f ⊗ₘ g.hom.f := by
  change (centerToYDMap T (ydToCenterMap T f ⊗ₘ ydToCenterMap T g)).hom.f = _
  rw [centerToYDMap_hom_f]; rfl

private lemma yd_assoc_hom_f (M N K : YetterDrinfeld T) :
    (α_ M N K).hom.hom.f = (α_ M.alg.A N.alg.A K.alg.A).hom := by
  change ((eqToHom (ydToCenterObj_centerToYDObj T (ydToCenterObj T M ⊗ ydToCenterObj T N))).f.f ▷
        K.alg.A) ≫
      (α_ M.alg.A N.alg.A K.alg.A).hom ≫
      (M.alg.A ◁ (eqToHom (ydToCenterObj_centerToYDObj T
        (ydToCenterObj T N ⊗ ydToCenterObj T K)).symm).f.f) =
    (α_ M.alg.A N.alg.A K.alg.A).hom
  rw [eqToHom_ydc_tensor_f, eqToHom_ydc_tensor_symm_f]
  erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

private lemma yd_assoc_inv_f (M N K : YetterDrinfeld T) :
    (α_ M N K).inv.hom.f = (α_ M.alg.A N.alg.A K.alg.A).inv := by
  have hinv : (α_ (ydToCenterObj T M) (ydToCenterObj T N) (ydToCenterObj T K)).inv.f.f =
      (α_ M.alg.A N.alg.A K.alg.A).inv := by
    rw [Center.associator_inv_f]; rfl
  change (M.alg.A ◁ (eqToHom (ydToCenterObj_centerToYDObj T
        (ydToCenterObj T N ⊗ ydToCenterObj T K))).f.f) ≫
      (α_ (ydToCenterObj T M) (ydToCenterObj T N) (ydToCenterObj T K)).inv.f.f ≫
      ((eqToHom (ydToCenterObj_centerToYDObj T
        (ydToCenterObj T M ⊗ ydToCenterObj T N)).symm).f.f ▷ K.alg.A) =
    (α_ M.alg.A N.alg.A K.alg.A).inv
  rw [hinv, eqToHom_ydc_tensor_f, eqToHom_ydc_tensor_symm_f]
  erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

private lemma yd_leftUnitor_hom_f (M : YetterDrinfeld T) :
    (λ_ M).hom.hom.f = (λ_ M.alg.A).hom := by
  change (((eqToHom (ydToCenterObj_centerToYDObj T
        (𝟙_ (Center (Monad.Algebra T.toMonad))))).f.f ▷ M.alg.A) ≫ (λ_ M.alg.A).hom) ≫
      (eqToHom (centerToYDObj_ydToCenterObj T M)).hom.f = (λ_ M.alg.A).hom
  rw [eqToHom_ydc_unit_f, eqToHom_cyd_f]
  erw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]

private lemma yd_rightUnitor_hom_f (M : YetterDrinfeld T) :
    (ρ_ M).hom.hom.f = (ρ_ M.alg.A).hom := by
  change ((M.alg.A ◁ (eqToHom (ydToCenterObj_centerToYDObj T
        (𝟙_ (Center (Monad.Algebra T.toMonad))))).f.f) ≫ (ρ_ M.alg.A).hom) ≫
      (eqToHom (centerToYDObj_ydToCenterObj T M)).hom.f = (ρ_ M.alg.A).hom
  rw [eqToHom_ydc_unit_f, eqToHom_cyd_f]
  erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

noncomputable local instance ydMonoidalCategory : MonoidalCategory (YetterDrinfeld T) where
  tensorHom_def f g := by
    apply ydHom_ext; ext
    simp only [yd_comp_hom_f, yd_tensorHom_hom_f, yd_whiskerLeft_hom_f, yd_whiskerRight_hom_f]
    exact tensorHom_def f.hom.f g.hom.f
  id_tensorHom_id M N := by
    apply ydHom_ext; ext
    simp [yd_id_hom_f, yd_tensorHom_hom_f]; rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    apply ydHom_ext; ext
    simp only [yd_comp_hom_f, yd_tensorHom_hom_f]
    exact tensorHom_comp_tensorHom f₁.hom.f f₂.hom.f g₁.hom.f g₂.hom.f
  whiskerLeft_id M N := by
    apply ydHom_ext; ext
    simp [yd_id_hom_f, yd_whiskerLeft_hom_f]; rfl
  id_whiskerRight M N := by
    apply ydHom_ext; ext
    simp [yd_id_hom_f, yd_whiskerRight_hom_f]; rfl
  associator_naturality f₁ f₂ f₃ := by
    apply ydHom_ext; ext
    simp only [yd_comp_hom_f, yd_tensorHom_hom_f, yd_assoc_hom_f]
    exact associator_naturality f₁.hom.f f₂.hom.f f₃.hom.f
  leftUnitor_naturality f := by
    apply ydHom_ext; ext
    simp only [yd_comp_hom_f, yd_whiskerLeft_hom_f, yd_leftUnitor_hom_f]
    exact leftUnitor_naturality f.hom.f
  rightUnitor_naturality f := by
    apply ydHom_ext; ext
    simp only [yd_comp_hom_f, yd_whiskerRight_hom_f, yd_rightUnitor_hom_f]
    exact rightUnitor_naturality f.hom.f
  pentagon M N K L := by
    apply ydHom_ext; ext
    simp only [yd_comp_hom_f, yd_whiskerLeft_hom_f, yd_whiskerRight_hom_f, yd_assoc_hom_f]
    exact pentagon M.alg.A N.alg.A K.alg.A L.alg.A
  triangle M N := by
    apply ydHom_ext; ext
    simp only [yd_comp_hom_f, yd_whiskerLeft_hom_f, yd_whiskerRight_hom_f, yd_assoc_hom_f,
      yd_leftUnitor_hom_f, yd_rightUnitor_hom_f]
    exact triangle M.alg.A N.alg.A

noncomputable local instance ydBraidedCategory : BraidedCategory (YetterDrinfeld T) where
  braiding M N :=
    { hom := centerToYDMap T (BraidedCategory.braiding (ydToCenterObj T M) (ydToCenterObj T N)).hom
      inv := centerToYDMap T (BraidedCategory.braiding (ydToCenterObj T M) (ydToCenterObj T N)).inv
      hom_inv_id := by
        apply ydHom_ext; ext
        rw [yd_comp_hom_f, yd_id_hom_f, centerToYDMap_hom_f, centerToYDMap_hom_f]
        exact congrArg (fun g => g.f.f)
          (BraidedCategory.braiding (ydToCenterObj T M) (ydToCenterObj T N)).hom_inv_id
      inv_hom_id := by
        apply ydHom_ext; ext
        rw [yd_comp_hom_f, yd_id_hom_f, centerToYDMap_hom_f, centerToYDMap_hom_f]
        exact congrArg (fun g => g.f.f)
          (BraidedCategory.braiding (ydToCenterObj T M) (ydToCenterObj T N)).inv_hom_id }
  braiding_naturality_right M {_ _} g := by
    apply ydHom_ext; ext
    simp only [yd_comp_hom_f, yd_whiskerLeft_hom_f, yd_whiskerRight_hom_f, centerToYDMap_hom_f]
    exact congrArg (fun h => h.f.f)
      (BraidedCategory.braiding_naturality_right (ydToCenterObj T M) (ydToCenterMap T g))
  braiding_naturality_left {_ _} f N := by
    apply ydHom_ext; ext
    simp only [yd_comp_hom_f, yd_whiskerLeft_hom_f, yd_whiskerRight_hom_f, centerToYDMap_hom_f]
    exact congrArg (fun h => h.f.f)
      (BraidedCategory.braiding_naturality_left (ydToCenterMap T f) (ydToCenterObj T N))
  hexagon_forward M N K := by
    apply ydHom_ext; ext
    have hhex := congrArg (fun h => h.f.f)
      (BraidedCategory.hexagon_forward (ydToCenterObj T M) (ydToCenterObj T N) (ydToCenterObj T K))
    simp only [yd_comp_hom_f, yd_assoc_hom_f, yd_whiskerRight_hom_f, yd_whiskerLeft_hom_f,
      centerToYDMap_hom_f]
    exact hhex
  hexagon_reverse M N K := by
    apply ydHom_ext; ext
    have hhex := congrArg (fun h => h.f.f)
      (BraidedCategory.hexagon_reverse (ydToCenterObj T M) (ydToCenterObj T N) (ydToCenterObj T K))
    have heq : ydToCenterObj T (M ⊗ N) = ydToCenterObj T M ⊗ ydToCenterObj T N :=
      ydToCenterObj_centerToYDObj T (ydToCenterObj T M ⊗ ydToCenterObj T N)
    have hcomm := congrArg (fun h => h.f.f)
      (BraidedCategory.braiding_naturality_left (eqToHom heq) (ydToCenterObj T K))
    have hβMN :
        (BraidedCategory.braiding (ydToCenterObj T (M ⊗ N)) (ydToCenterObj T K)).hom.f.f =
          (BraidedCategory.braiding (ydToCenterObj T M ⊗ ydToCenterObj T N)
            (ydToCenterObj T K)).hom.f.f := by
      change ((eqToHom heq).f.f ▷ K.alg.A) ≫
          (BraidedCategory.braiding (ydToCenterObj T M ⊗ ydToCenterObj T N)
            (ydToCenterObj T K)).hom.f.f =
        (BraidedCategory.braiding (ydToCenterObj T (M ⊗ N)) (ydToCenterObj T K)).hom.f.f ≫
          (K.alg.A ◁ (eqToHom heq).f.f) at hcomm
      rw [eqToHom_ydc_tensor_f] at hcomm
      erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id] at hcomm
      exact hcomm.symm
    simp only [yd_comp_hom_f, yd_assoc_inv_f, yd_whiskerLeft_hom_f, yd_whiskerRight_hom_f,
      centerToYDMap_hom_f, hβMN]
    have hinv1 : (α_ (ydToCenterObj T M) (ydToCenterObj T N) (ydToCenterObj T K)).inv.f.f =
        (α_ M.alg.A N.alg.A K.alg.A).inv := by rw [Center.associator_inv_f]; rfl
    have hinv2 : (α_ (ydToCenterObj T K) (ydToCenterObj T M) (ydToCenterObj T N)).inv.f.f =
        (α_ K.alg.A M.alg.A N.alg.A).inv := by rw [Center.associator_inv_f]; rfl
    have hinv3 : (α_ (ydToCenterObj T M) (ydToCenterObj T K) (ydToCenterObj T N)).inv.f.f =
        (α_ M.alg.A K.alg.A N.alg.A).inv := by rw [Center.associator_inv_f]; rfl
    change (α_ (ydToCenterObj T M) (ydToCenterObj T N) (ydToCenterObj T K)).inv.f.f ≫
        (BraidedCategory.braiding (ydToCenterObj T M ⊗ ydToCenterObj T N)
          (ydToCenterObj T K)).hom.f.f ≫
        (α_ (ydToCenterObj T K) (ydToCenterObj T M) (ydToCenterObj T N)).inv.f.f =
      M.alg.A ◁ (BraidedCategory.braiding (ydToCenterObj T N) (ydToCenterObj T K)).hom.f.f ≫
        (α_ (ydToCenterObj T M) (ydToCenterObj T K) (ydToCenterObj T N)).inv.f.f ≫
        (BraidedCategory.braiding (ydToCenterObj T M) (ydToCenterObj T K)).hom.f.f ▷ N.alg.A
      at hhex
    rw [hinv1, hinv2, hinv3] at hhex
    exact hhex

noncomputable local instance ydToCenterMonoidal : (ydEquivCenter T).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (eqToIso (ydToCenterObj_centerToYDObj T (𝟙_ (Center (Monad.Algebra T.toMonad))))).symm
      μIso := fun M N =>
        (eqToIso (ydToCenterObj_centerToYDObj T (ydToCenterObj T M ⊗ ydToCenterObj T N))).symm
      μIso_hom_natural_left := fun {M₁ M₂} f N => by
        ext
        change (f.hom.f ▷ N.alg.A) ≫
            (eqToHom (ydToCenterObj_centerToYDObj T
              (ydToCenterObj T M₂ ⊗ ydToCenterObj T N)).symm).f.f =
          (eqToHom (ydToCenterObj_centerToYDObj T
              (ydToCenterObj T M₁ ⊗ ydToCenterObj T N)).symm).f.f ≫
            (f ▷ N).hom.f
        rw [yd_whiskerRight_hom_f, eqToHom_ydc_tensor_symm_f, eqToHom_ydc_tensor_symm_f]
        erw [Category.comp_id, Category.id_comp]
      μIso_hom_natural_right := fun M g => by
        ext
        change (M.alg.A ◁ g.hom.f) ≫
            (eqToHom (ydToCenterObj_centerToYDObj T
              (ydToCenterObj T M ⊗ ydToCenterObj T _)).symm).f.f =
          (eqToHom (ydToCenterObj_centerToYDObj T
              (ydToCenterObj T M ⊗ ydToCenterObj T _)).symm).f.f ≫
            (M ◁ g).hom.f
        rw [yd_whiskerLeft_hom_f, eqToHom_ydc_tensor_symm_f, eqToHom_ydc_tensor_symm_f]
        erw [Category.comp_id, Category.id_comp]
      associativity := fun M N K => by
        ext
        change ((eqToHom (ydToCenterObj_centerToYDObj T
              (ydToCenterObj T M ⊗ ydToCenterObj T N)).symm).f.f ▷ K.alg.A) ≫
            (eqToHom (ydToCenterObj_centerToYDObj T
              (ydToCenterObj T (M ⊗ N) ⊗ ydToCenterObj T K)).symm).f.f ≫
            (α_ M N K).hom.hom.f =
          (α_ M.alg.A N.alg.A K.alg.A).hom ≫
            (M.alg.A ◁ (eqToHom (ydToCenterObj_centerToYDObj T
              (ydToCenterObj T N ⊗ ydToCenterObj T K)).symm).f.f) ≫
            (eqToHom (ydToCenterObj_centerToYDObj T
              (ydToCenterObj T M ⊗ ydToCenterObj T (N ⊗ K))).symm).f.f
        rw [yd_assoc_hom_f, eqToHom_ydc_tensor_symm_f, eqToHom_ydc_tensor_symm_f,
          eqToHom_ydc_tensor_symm_f, eqToHom_ydc_tensor_symm_f]
        erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
      left_unitality := fun M => by
        ext
        change (λ_ M.alg.A).hom =
          ((eqToHom (ydToCenterObj_centerToYDObj T
              (𝟙_ (Center (Monad.Algebra T.toMonad)))).symm).f.f ▷ M.alg.A) ≫
            (eqToHom (ydToCenterObj_centerToYDObj T
              (ydToCenterObj T (𝟙_ (YetterDrinfeld T)) ⊗ ydToCenterObj T M)).symm).f.f ≫
            (λ_ M).hom.hom.f
        rw [yd_leftUnitor_hom_f, eqToHom_ydc_unit_symm_f, eqToHom_ydc_tensor_symm_f]
        erw [MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp]
      right_unitality := fun M => by
        ext
        change (ρ_ M.alg.A).hom =
          (M.alg.A ◁ (eqToHom (ydToCenterObj_centerToYDObj T
              (𝟙_ (Center (Monad.Algebra T.toMonad)))).symm).f.f) ≫
            (eqToHom (ydToCenterObj_centerToYDObj T
              (ydToCenterObj T M ⊗ ydToCenterObj T (𝟙_ (YetterDrinfeld T)))).symm).f.f ≫
            (ρ_ M).hom.hom.f
        rw [yd_rightUnitor_hom_f, eqToHom_ydc_unit_symm_f, eqToHom_ydc_tensor_symm_f]
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp] }

noncomputable local instance ydToCenterBraided : (ydEquivCenter T).functor.Braided where
  braided M N := by
    ext
    have hbr : (BraidedCategory.braiding M N).hom.hom.f =
        (BraidedCategory.braiding (ydToCenterObj T M) (ydToCenterObj T N)).hom.f.f := by
      change (centerToYDMap T _).hom.f = _
      rw [centerToYDMap_hom_f]
    change (eqToHom (ydToCenterObj_centerToYDObj T
          (ydToCenterObj T M ⊗ ydToCenterObj T N)).symm).f.f ≫
        (BraidedCategory.braiding M N).hom.hom.f =
      (BraidedCategory.braiding (ydToCenterObj T M) (ydToCenterObj T N)).hom.f.f ≫
        (eqToHom (ydToCenterObj_centerToYDObj T
          (ydToCenterObj T N ⊗ ydToCenterObj T M)).symm).f.f
    rw [hbr, eqToHom_ydc_tensor_symm_f, eqToHom_ydc_tensor_symm_f]
    erw [Category.id_comp, Category.comp_id]

end AlgMonoidal

-- ============================================================================
-- Section 4: Group Hopf Monad on Type u and Classical Group YD Modules
-- ============================================================================

section GroupHopf

variable (G : Type u) [Group G]

private def groupMonad : Monad (Type u) where
  obj X := G × X
  map f := TypeCat.ofHom (fun p => (p.1, f p.2))
  map_id _ := rfl
  map_comp _ _ := rfl
  η :=
    { app := fun _ => TypeCat.ofHom (fun x => (1, x))
      naturality := fun _ _ _ => rfl }
  μ :=
    { app := fun _ => TypeCat.ofHom (fun p => (p.1 * p.2.1, p.2.2))
      naturality := fun _ _ _ => rfl }
  assoc _ := ConcreteCategory.hom_ext _ _ (fun ⟨g, h, x⟩ => Prod.ext (mul_assoc g h x.1).symm rfl)
  left_unit _ := ConcreteCategory.hom_ext _ _ (fun ⟨g, _x⟩ => Prod.ext (one_mul g) rfl)
  right_unit _ := ConcreteCategory.hom_ext _ _ (fun ⟨g, _x⟩ => Prod.ext (mul_one g) rfl)

local instance groupOplax : (groupMonad G).toFunctor.OplaxMonoidal where
  η := TypeCat.ofHom (fun _ => PUnit.unit)
  δ _ _ := TypeCat.ofHom (fun p => ((p.1, p.2.1), (p.1, p.2.2)))
  δ_natural_left _ _ := rfl
  δ_natural_right _ _ := rfl
  oplax_associativity _ _ _ := rfl
  oplax_left_unitality _ := rfl
  oplax_right_unitality _ := rfl

private def groupBimonad : Bimonad (Type u) where
  toMonad := groupMonad G
  oplax := groupOplax G
  η_unit := rfl
  η_tensor _ _ := rfl
  μ_unit := rfl
  μ_tensor _ _ := rfl

private def groupHopfMonad : HopfMonad (Type u) where
  toBimonad := groupBimonad G
  leftFusion_iso _X _Y :=
    ⟨⟨TypeCat.ofHom (fun p => (p.1.1, (p.1.2, (p.1.1⁻¹ * p.2.1, p.2.2)))),
      ConcreteCategory.hom_ext _ _ (fun ⟨g, _x, h, _y⟩ =>
        Prod.ext rfl (Prod.ext rfl (Prod.ext (inv_mul_cancel_left g h) rfl))),
      ConcreteCategory.hom_ext _ _ (fun ⟨⟨g, _x⟩, ⟨k, _y⟩⟩ =>
        Prod.ext rfl (Prod.ext (mul_inv_cancel_left g k) rfl))⟩⟩
  rightFusion_iso _X _Y :=
    ⟨⟨TypeCat.ofHom (fun p => (p.2.1, ((p.2.1⁻¹ * p.1.1, p.1.2), p.2.2))),
      ConcreteCategory.hom_ext _ _ (fun ⟨g, ⟨h, _x⟩, _y⟩ =>
        Prod.ext rfl (Prod.ext (Prod.ext (inv_mul_cancel_left g h) rfl) rfl)),
      ConcreteCategory.hom_ext _ _ (fun ⟨⟨k, _x⟩, ⟨g, _y⟩⟩ =>
        Prod.ext (Prod.ext (mul_inv_cancel_left g k) rfl) rfl)⟩⟩

private def classicalToYD (M : ClassicalGroupYD G) :
    YetterDrinfeld (groupHopfMonad G).toBimonad where
  alg :=
    { A := M.carrier
      a := TypeCat.ofHom (fun p => M.act p.1 p.2)
      unit := ConcreteCategory.hom_ext _ _ (fun m => M.act_one m)
      assoc := ConcreteCategory.hom_ext _ _ (fun ⟨g, h, m⟩ => M.act_mul g h m) }
  σ _ := TypeCat.ofHom (fun p => ((M.deg p.1, p.2), p.1))
  σ_natural _ := rfl
  σ_monoidal _ _ := rfl
  yd_compat _ :=
    ConcreteCategory.hom_ext _ _ (fun ⟨g, m, u⟩ => by
      apply Prod.ext
      · apply Prod.ext
        · change g * M.deg m = M.deg (M.act g m) * g
          rw [M.yd_conj g m, inv_mul_cancel_right]
        · rfl
      · rfl)
  free_iso _ :=
    ⟨⟨TypeCat.ofHom (fun p => (p.2, ((M.deg p.2)⁻¹ * p.1.1, p.1.2))),
      ConcreteCategory.hom_ext _ _ (fun ⟨m, g, u⟩ =>
        Prod.ext rfl (Prod.ext (inv_mul_cancel_left (M.deg m) g) rfl)),
      ConcreteCategory.hom_ext _ _ (fun ⟨⟨k, u⟩, m⟩ =>
        Prod.ext (Prod.ext (mul_inv_cancel_left (M.deg m) k) rfl) rfl)⟩⟩

private lemma yd_sigma_eval (M : YetterDrinfeld (groupHopfMonad G).toBimonad) :
    ∀ (U : Type u) (m : M.alg.A) (u : U),
      M.σ U (m, u) = (((M.σ PUnit.{u + 1} (m, PUnit.unit)).1.1, u), m) := by
  let d : M.alg.A → G := fun m => (M.σ PUnit.{u + 1} (m, PUnit.unit)).1.1
  let f : M.alg.A → M.alg.A := fun m => (M.σ PUnit.{u + 1} (m, PUnit.unit)).2
  have hnat : ∀ (U : Type u) (m : M.alg.A) (u : U),
      M.σ U (m, u) = ((d m, u), f m) := by
    intro U m u
    let c : PUnit.{u + 1} ⟶ U := TypeCat.ofHom (fun _ => u)
    exact congrArg (fun k => k (m, PUnit.unit)) (M.σ_natural c)
  have hidem : ∀ m : M.alg.A, f (f m) = f m := by
    intro m
    have h := congrArg (fun k => (k (m, (PUnit.unit, PUnit.unit))).2)
      (M.σ_monoidal PUnit.{u + 1} PUnit.{u + 1})
    have hL : (M.σ (PUnit.{u + 1} × PUnit.{u + 1}) (m, (PUnit.unit, PUnit.unit))).2 = f m := by
      rw [hnat (PUnit.{u + 1} × PUnit.{u + 1}) m (PUnit.unit, PUnit.unit)]
    change (M.σ (PUnit.{u + 1} × PUnit.{u + 1}) (m, (PUnit.unit, PUnit.unit))).2 =
      (M.σ PUnit.{u + 1} ((M.σ PUnit.{u + 1} (m, PUnit.unit)).2, PUnit.unit)).2 at h
    rw [hL] at h
    exact h.symm
  have hf_id : ∀ m : M.alg.A, f m = m := by
    intro m
    let e := M.σ ((groupHopfMonad G).obj PUnit.{u + 1}) ≫
      ((groupHopfMonad G).μ.app PUnit.{u + 1} ▷ M.alg.A)
    have he : IsIso e := M.free_iso PUnit.{u + 1}
    have hsurj : e (inv e ((1, PUnit.unit), m)) = ((1, PUnit.unit), m) :=
      congrArg (fun k => k ((1, PUnit.unit), m)) (IsIso.inv_hom_id e)
    let p := inv e ((1, PUnit.unit), m)
    have hp : (e p).2 = m := congrArg Prod.snd hsurj
    have he2 : (e p).2 = f p.1 := by
      change (M.σ (G × PUnit.{u + 1}) (p.1, p.2)).2 = f p.1
      rw [hnat (G × PUnit.{u + 1}) p.1 p.2]
    have hfm : f p.1 = m := he2.symm.trans hp
    rw [← hfm, hidem p.1]
  intro U m u
  rw [hnat U m u, hf_id m]

private def ydToClassical (M : YetterDrinfeld (groupHopfMonad G).toBimonad) :
    ClassicalGroupYD G where
  carrier := M.alg.A
  act g m := M.alg.a (g, m)
  act_one m := congrArg (fun k => k m) M.alg.unit
  act_mul g h m := congrArg (fun k => k (g, (h, m))) M.alg.assoc
  deg m := (M.σ PUnit.{u + 1} (m, PUnit.unit)).1.1
  yd_conj g m := by
    have h := congrArg (fun k => (k (g, (m, PUnit.unit))).1.1) (M.yd_compat PUnit.{u + 1})
    have hL : g * (M.σ PUnit.{u + 1} (m, PUnit.unit)).1.1 =
        (M.σ (G × PUnit.{u + 1}) (M.alg.a (g, m), (g, PUnit.unit))).1.1 *
          (M.σ (G × PUnit.{u + 1}) (M.alg.a (g, m), (g, PUnit.unit))).1.2.1 := h
    rw [yd_sigma_eval G M (G × PUnit.{u + 1}) (M.alg.a (g, m)) (g, PUnit.unit)] at hL
    exact eq_mul_inv_of_mul_eq hL.symm

private lemma ydToClassical_classicalToYD (M : ClassicalGroupYD G) :
    ydToClassical G (classicalToYD G M) = M := by
  cases M
  rfl

private lemma classicalToYD_ydToClassical (M : YetterDrinfeld (groupHopfMonad G).toBimonad) :
    classicalToYD G (ydToClassical G M) = M := by
  cases M with
  | mk alg σ σ_nat σ_mon yd_c free_i =>
    have hσ : (fun U => TypeCat.ofHom (fun p : alg.A × U =>
        (((σ PUnit.{u + 1} (p.1, PUnit.unit)).1.1, p.2), p.1))) = σ := by
      funext U
      exact ConcreteCategory.hom_ext _ _ (fun ⟨m, u⟩ =>
        (yd_sigma_eval G ⟨alg, σ, σ_nat, σ_mon, yd_c, free_i⟩ U m u).symm)
    cases alg with
    | mk A a unit assoc =>
      dsimp [classicalToYD, ydToClassical]
      congr 1

end GroupHopf

end OMA.S_mo_463909.Proof

theorem OMA.solution : type_of% @OMA.S_mo_463909.main := by
  open CategoryTheory MonoidalCategory OMA.S_mo_463909 OMA.S_mo_463909.Proof in
  constructor
  · intro C _ _ T
    refine ⟨algMonoidalCategory T, ydCategory T, ydMonoidalCategory T, ydBraidedCategory T,
      ydEquivCenter T, ydToCenterBraided T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro M N
      exact ⟨rfl, HEq.rfl⟩
    · exact ⟨rfl, HEq.rfl⟩
    · intro M N
      exact ⟨Equiv.refl _⟩
    · intro M N
      rfl
    · intro M
      exact ⟨rfl, fun X => HEq.rfl⟩
    · intro M N
      exact HEq.rfl
  · intro G _
    refine ⟨groupHopfMonad G, fun X => Equiv.refl _, classicalToYD G, ydToClassical G,
      fun M => Equiv.refl _, ydToClassical_classicalToYD G, classicalToYD_ydToClassical G,
      ?_, ?_, ?_⟩
    · intro M g m; rfl
    · intro M U m u; rfl
    · intro M N m n; rfl
