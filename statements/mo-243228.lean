import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# MathOverflow 243228: Monoidality of the realization comparison `|FX_•| ≅ F|X_•|`

Formalization of the main question and answer from MathOverflow 243228:
Given symmetric monoidal categories `V₁, V₂`, cosimplicial objects `Dᵢ : Δ ⥤ Vᵢ` with
coend realizations `|X_•| = ∫^n X_n ⊗ Dᵢ^n`, a lax symmetric monoidal functor
`F : V₁ ⥤ V₂`, and a cosimplicial isomorphism `φ : D₁ ⋙ F ≅ D₂`, there is a canonical
comparison natural transformation `τ : |F(-)| ⟶ F(|-|)`.

We state:
1. (Positive criterion) When `D₁, D₂` carry cosimplicial comonoid structures inducing the
   oplax monoidal structures of strong monoidal realizations `R₁, R₂`, and `(F, φ)` is
   compatible with the comonoid structures (`ComonoidCompat`), `τ` is a lax monoidal
   natural transformation (`NatTrans.IsMonoidal`).
2. (Negative counterexample) In general, without compatibility of `φ` with the monoidal
   structure on `D`, `τ` need NOT be a monoidal natural transformation — even when
   `V₁ = V₂ = Type`, `F = 𝟭 Type` is the identity strict symmetric monoidal left adjoint,
   and `R` is lax symmetric monoidal.
3. (Cartesian corollary) For any cartesian monoidal categories `V₁, V₂` (covering both
   simplicial sets and topological spaces) with the canonical cartesian diagonal comonoids
   on `D₁, D₂`, whenever `F : V₁ ⥤ V₂` preserves the terminal object and binary products
   via its lax monoidal structure, `ComonoidCompat` holds automatically for every
   cosimplicial isomorphism `φ`, so `τ` is automatically monoidal.
-/

namespace OMA.S_mo_243228

open CategoryTheory MonoidalCategory BraidedCategory

/-- A cowedge for the functor tensor product `X ⊗_Δ D` with apex `W`. -/
structure TensorCowedge {V : Type*} [Category V] [MonoidalCategory V]
    (X : SimplexCategoryᵒᵖ ⥤ V) (D : SimplexCategory ⥤ V) (W : V) where
  ι : ∀ n : SimplexCategory, X.obj (Opposite.op n) ⊗ D.obj n ⟶ W
  dinatural : ∀ {m n : SimplexCategory} (f : m ⟶ n),
    (X.map f.op ▷ D.obj m) ≫ ι m = (X.obj (Opposite.op n) ◁ D.map f) ≫ ι n

/-- Universal property of a coend cowedge `∫^n X_n ⊗ D^n`. -/
def IsTensorCoend {V : Type*} [Category V] [MonoidalCategory V]
    {X : SimplexCategoryᵒᵖ ⥤ V} {D : SimplexCategory ⥤ V} {W : V}
    (c : TensorCowedge X D W) : Prop :=
  ∀ (Z : V) (c' : TensorCowedge X D Z),
    ∃! (desc : W ⟶ Z), ∀ n : SimplexCategory, c.ι n ≫ desc = c'.ι n

/-- Realization functor `|-| = - ⊗_Δ D` packaged with its universal coend cowedges. -/
structure RealizationData {V : Type*} [Category V] [MonoidalCategory V]
    (D : SimplexCategory ⥤ V) where
  R : (SimplexCategoryᵒᵖ ⥤ V) ⥤ V
  ι : ∀ X : SimplexCategoryᵒᵖ ⥤ V, TensorCowedge X D (R.obj X)
  isCoend : ∀ X : SimplexCategoryᵒᵖ ⥤ V, IsTensorCoend (ι X)
  map_ι : ∀ {X Y : SimplexCategoryᵒᵖ ⥤ V} (α : X ⟶ Y) (n : SimplexCategory),
    (ι X).ι n ≫ R.map α = (α.app (Opposite.op n) ▷ D.obj n) ≫ (ι Y).ι n

/-- The canonical cowedge from `(X ⋙ F) ⊗_Δ D₂` into `F(R₁(X))` induced by `F.LaxMonoidal`
and `φ : D₁ ⋙ F ≅ D₂`. -/
def comparisonCowedge {V₁ V₂ : Type*} [Category V₁] [Category V₂]
    [MonoidalCategory V₁] [MonoidalCategory V₂]
    {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
    (F : V₁ ⥤ V₂) [F.LaxMonoidal] (φ : D₁ ⋙ F ≅ D₂)
    (R₁ : RealizationData D₁) (X : SimplexCategoryᵒᵖ ⥤ V₁) :
    TensorCowedge (X ⋙ F) D₂ (F.obj (R₁.R.obj X)) where
  ι n :=
    (F.obj (X.obj (Opposite.op n)) ◁ φ.inv.app n) ≫
    Functor.LaxMonoidal.μ F (X.obj (Opposite.op n)) (D₁.obj n) ≫
    F.map ((R₁.ι X).ι n)
  dinatural {m n} f := by
    have hφ : D₂.map f ≫ φ.inv.app n = φ.inv.app m ≫ F.map (D₁.map f) := φ.inv.naturality f
    calc
      (F.map (X.map f.op) ▷ D₂.obj m) ≫
        (F.obj (X.obj (Opposite.op m)) ◁ φ.inv.app m) ≫
        Functor.LaxMonoidal.μ F _ _ ≫ F.map ((R₁.ι X).ι m)
          = (F.obj (X.obj (Opposite.op n)) ◁ φ.inv.app m) ≫
            (F.map (X.map f.op) ▷ F.obj (D₁.obj m)) ≫
            Functor.LaxMonoidal.μ F _ _ ≫ F.map ((R₁.ι X).ι m) := by
              rw [← Category.assoc, ← whisker_exchange, Category.assoc]; rfl
      _ = (F.obj (X.obj (Opposite.op n)) ◁ φ.inv.app m) ≫
            Functor.LaxMonoidal.μ F _ _ ≫
            F.map ((X.map f.op ▷ D₁.obj m) ≫ (R₁.ι X).ι m) := by
              rw [Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp]
      _ = (F.obj (X.obj (Opposite.op n)) ◁ φ.inv.app m) ≫
            Functor.LaxMonoidal.μ F _ _ ≫
            F.map ((X.obj (Opposite.op n) ◁ D₁.map f) ≫ (R₁.ι X).ι n) := by
              rw [(R₁.ι X).dinatural f]
      _ = (F.obj (X.obj (Opposite.op n)) ◁ φ.inv.app m) ≫
            (F.obj (X.obj (Opposite.op n)) ◁ F.map (D₁.map f)) ≫
            Functor.LaxMonoidal.μ F _ _ ≫ F.map ((R₁.ι X).ι n) := by
              rw [F.map_comp, Functor.LaxMonoidal.μ_natural_right_assoc]
      _ = (F.obj (X.obj (Opposite.op n)) ◁ (φ.inv.app m ≫ F.map (D₁.map f))) ≫
            Functor.LaxMonoidal.μ F _ _ ≫ F.map ((R₁.ι X).ι n) := by
              rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
      _ = (F.obj (X.obj (Opposite.op n)) ◁ (D₂.map f ≫ φ.inv.app n)) ≫
            Functor.LaxMonoidal.μ F _ _ ≫ F.map ((R₁.ι X).ι n) := by
              rw [hφ]
      _ = (F.obj (X.obj (Opposite.op n)) ◁ D₂.map f) ≫
            (F.obj (X.obj (Opposite.op n)) ◁ φ.inv.app n) ≫
            Functor.LaxMonoidal.μ F _ _ ≫ F.map ((R₁.ι X).ι n) := by
              rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Universal induced morphism out of a coend cowedge. -/
noncomputable def coendDesc {V : Type*} [Category V] [MonoidalCategory V]
    {X : SimplexCategoryᵒᵖ ⥤ V} {D : SimplexCategory ⥤ V} {W Z : V}
    {c : TensorCowedge X D W} (hc : IsTensorCoend c) (c' : TensorCowedge X D Z) : W ⟶ Z :=
  Classical.choose (hc Z c')

/-- The canonical comparison natural transformation `τ : |F(-)| ⟶ F(|-|)`. -/
noncomputable def comparisonNatTrans {V₁ V₂ : Type*} [Category V₁] [Category V₂]
    [MonoidalCategory V₁] [MonoidalCategory V₂]
    {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
    (F : V₁ ⥤ V₂) [F.LaxMonoidal] (φ : D₁ ⋙ F ≅ D₂)
    (R₁ : RealizationData D₁) (R₂ : RealizationData D₂) :
    ((Functor.whiskeringRight SimplexCategoryᵒᵖ V₁ V₂).obj F) ⋙ R₂.R ⟶ R₁.R ⋙ F where
  app X := coendDesc (R₂.isCoend (X ⋙ F)) (comparisonCowedge F φ R₁ X)
  naturality {X Y} α := by
    have hX : ∀ n, (R₂.ι (X ⋙ F)).ι n ≫
        coendDesc (R₂.isCoend (X ⋙ F)) (comparisonCowedge F φ R₁ X) =
        (comparisonCowedge F φ R₁ X).ι n :=
      (Classical.choose_spec (R₂.isCoend (X ⋙ F) (F.obj (R₁.R.obj X)) (comparisonCowedge F φ R₁ X))).1
    have hY : ∀ n, (R₂.ι (Y ⋙ F)).ι n ≫
        coendDesc (R₂.isCoend (Y ⋙ F)) (comparisonCowedge F φ R₁ Y) =
        (comparisonCowedge F φ R₁ Y).ι n :=
      (Classical.choose_spec (R₂.isCoend (Y ⋙ F) (F.obj (R₁.R.obj Y)) (comparisonCowedge F φ R₁ Y))).1
    let c' : TensorCowedge (X ⋙ F) D₂ (F.obj (R₁.R.obj Y)) :=
      { ι := fun n => (R₂.ι (X ⋙ F)).ι n ≫
          R₂.R.map (Functor.whiskerRight α F) ≫
          coendDesc (R₂.isCoend (Y ⋙ F)) (comparisonCowedge F φ R₁ Y)
        dinatural := fun {m n} f => by
          simp only [← Category.assoc]
          rw [(R₂.ι (X ⋙ F)).dinatural f] }
    have huniq := (Classical.choose_spec (R₂.isCoend (X ⋙ F) (F.obj (R₁.R.obj Y)) c')).2
    have h1 : R₂.R.map (Functor.whiskerRight α F) ≫
        coendDesc (R₂.isCoend (Y ⋙ F)) (comparisonCowedge F φ R₁ Y) =
        coendDesc (R₂.isCoend (X ⋙ F)) c' :=
      huniq _ (fun _ => rfl)
    have h2 : coendDesc (R₂.isCoend (X ⋙ F)) (comparisonCowedge F φ R₁ X) ≫
        F.map (R₁.R.map α) =
        coendDesc (R₂.isCoend (X ⋙ F)) c' := by
      refine huniq _ (fun n => ?_)
      dsimp only [c']
      rw [← Category.assoc, hX n, ← Category.assoc ((R₂.ι (X ⋙ F)).ι n),
          R₂.map_ι (Functor.whiskerRight α F) n, Category.assoc, hY n]
      dsimp only [comparisonCowedge, Functor.whiskerRight_app]
      rw [Category.assoc, Category.assoc, ← F.map_comp, R₁.map_ι α n, F.map_comp,
          ← Functor.LaxMonoidal.μ_natural_left_assoc]
      simp only [← Category.assoc]; congr 2; exact whisker_exchange (F.map (α.app (Opposite.op n))) (φ.inv.app n)
    exact h1.trans h2.symm

/-- A cosimplicial comonoid structure `(δ, ε)` on a cosimplicial object `D : Δ ⥤ V`. -/
structure CosimplicialComonoid {V : Type*} [Category V] [MonoidalCategory V]
    (D : SimplexCategory ⥤ V) where
  comul : D ⟶ D ⊗ D
  counit : D ⟶ 𝟙_ (SimplexCategory ⥤ V)

/-- Predicate stating that the oplax monoidal structure on `R.R` is induced on coends by
the cosimplicial comonoid `C`. -/
structure IsInducedOplax {V : Type*} [Category V] [MonoidalCategory V] [SymmetricCategory V]
    {D : SimplexCategory ⥤ V} (C : CosimplicialComonoid D)
    (R : RealizationData D) [R.R.OplaxMonoidal] : Prop where
  eta_spec : ∀ n : SimplexCategory,
    (R.ι (𝟙_ (SimplexCategoryᵒᵖ ⥤ V))).ι n ≫ Functor.OplaxMonoidal.η R.R =
      (𝟙_ V ◁ C.counit.app n) ≫ (λ_ (𝟙_ V)).hom
  delta_spec : ∀ (X Y : SimplexCategoryᵒᵖ ⥤ V) (n : SimplexCategory),
    (R.ι (X ⊗ Y)).ι n ≫ Functor.OplaxMonoidal.δ R.R X Y =
      ((X.obj (Opposite.op n) ⊗ Y.obj (Opposite.op n)) ◁ C.comul.app n) ≫
      tensorμ (X.obj (Opposite.op n)) (Y.obj (Opposite.op n)) (D.obj n) (D.obj n) ≫
      ((R.ι X).ι n ⊗ₘ (R.ι Y).ι n)

/-- Compatibility of `(F, φ)` with the cosimplicial comonoid structures `(C₁, C₂)`. -/
structure ComonoidCompat {V₁ V₂ : Type*} [Category V₁] [Category V₂]
    [MonoidalCategory V₁] [MonoidalCategory V₂]
    {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
    (F : V₁ ⥤ V₂) [F.LaxMonoidal] (φ : D₁ ⋙ F ≅ D₂)
    (C₁ : CosimplicialComonoid D₁) (C₂ : CosimplicialComonoid D₂) : Prop where
  counit_compat : ∀ n : SimplexCategory,
    φ.inv.app n ≫ F.map (C₁.counit.app n) = C₂.counit.app n ≫ Functor.LaxMonoidal.ε F
  comul_compat : ∀ n : SimplexCategory,
    φ.inv.app n ≫ F.map (C₁.comul.app n) =
      C₂.comul.app n ≫ (φ.inv.app n ⊗ₘ φ.inv.app n) ≫
      Functor.LaxMonoidal.μ F (D₁.obj n) (D₁.obj n)

/-- Canonical cartesian diagonal comonoid structure on any cosimplicial object in a
cartesian monoidal category. -/
def cartesianComonoid {V : Type*} [Category V] [CartesianMonoidalCategory V]
    (D : SimplexCategory ⥤ V) : CosimplicialComonoid D where
  comul :=
    { app := fun n => CartesianMonoidalCategory.lift (𝟙 (D.obj n)) (𝟙 (D.obj n))
      naturality := fun _ _ f => by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp }
  counit :=
    { app := fun n => CartesianMonoidalCategory.toUnit (D.obj n)
      naturality := fun _ _ _ => CartesianMonoidalCategory.toUnit_unique _ _ }

theorem main :
    (∀ {V₁ V₂ : Type} [Category V₁] [Category V₂]
      [MonoidalCategory V₁] [MonoidalCategory V₂]
      [SymmetricCategory V₁] [SymmetricCategory V₂]
      {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
      (C₁ : CosimplicialComonoid D₁) (C₂ : CosimplicialComonoid D₂)
      (R₁ : RealizationData D₁) (R₂ : RealizationData D₂)
      [R₁.R.Monoidal] [R₂.R.Monoidal]
      (_ : IsInducedOplax C₁ R₁) (_ : IsInducedOplax C₂ R₂)
      (F : V₁ ⥤ V₂) [F.LaxBraided] (φ : D₁ ⋙ F ≅ D₂),
      ComonoidCompat F φ C₁ C₂ →
      NatTrans.IsMonoidal (comparisonNatTrans F φ R₁ R₂)) ∧
    (∃ (D : SimplexCategory ⥤ Type) (R : RealizationData D) (_ : R.R.LaxMonoidal)
      (φ : D ⋙ 𝟭 Type ≅ D),
      ¬ NatTrans.IsMonoidal (comparisonNatTrans (𝟭 Type) φ R R)) ∧
    (∀ {V₁ V₂ : Type} [Category V₁] [Category V₂]
      [CartesianMonoidalCategory V₁] [CartesianMonoidalCategory V₂]
      [SymmetricCategory V₁] [SymmetricCategory V₂]
      {D₁ : SimplexCategory ⥤ V₁} {D₂ : SimplexCategory ⥤ V₂}
      (R₁ : RealizationData D₁) (R₂ : RealizationData D₂)
      [R₁.R.Monoidal] [R₂.R.Monoidal]
      (_ : IsInducedOplax (cartesianComonoid D₁) R₁)
      (_ : IsInducedOplax (cartesianComonoid D₂) R₂)
      (F : V₁ ⥤ V₂) [F.LaxBraided] (φ : D₁ ⋙ F ≅ D₂),
      (∀ Z : V₂, Subsingleton (Z ⟶ F.obj (𝟙_ V₁))) →
      (∀ (A B : V₁),
        (∀ {Z : V₂} (u v : Z ⟶ F.obj (A ⊗ B)),
          u ≫ F.map (CartesianMonoidalCategory.fst A B) =
            v ≫ F.map (CartesianMonoidalCategory.fst A B) →
          u ≫ F.map (CartesianMonoidalCategory.snd A B) =
            v ≫ F.map (CartesianMonoidalCategory.snd A B) →
          u = v) ∧
        Functor.LaxMonoidal.μ F A B ≫ F.map (CartesianMonoidalCategory.fst A B) =
          CartesianMonoidalCategory.fst (F.obj A) (F.obj B) ∧
        Functor.LaxMonoidal.μ F A B ≫ F.map (CartesianMonoidalCategory.snd A B) =
          CartesianMonoidalCategory.snd (F.obj A) (F.obj B)) →
      NatTrans.IsMonoidal (comparisonNatTrans F φ R₁ R₂)) := by
  sorry

end OMA.S_mo_243228
