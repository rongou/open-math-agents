import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# MathOverflow 424472: Mixed Lax-Unit / Oplax-Tensor (Foobar) Monoidal Functors

This file formalizes the mixed-variance monoidal functor structure asked about in
MathOverflow question 424472 (*Has anyone heard of a Lax Monoidal Functor where one of
the arrows is flipped?*): a functor `F : C ⥤ D` between monoidal categories equipped with
a **lax** unit morphism `ε : 𝟙_ D ⟶ F.obj (𝟙_ C)` and an **oplax** tensor natural
transformation `δ X Y : F.obj (X ⊗ Y) ⟶ F.obj X ⊗ F.obj Y`, satisfying the inverted
unitality squares and coassociativity hexagon specified in the question.

We formalize five structural results answering the question completely:
1. **2-Category Structure**: Foobar monoidal functors and foobar monoidal natural
   transformations form a 2-category (identity, composition, vertical and horizontal
   composition of 2-morphisms).
2. **Universal Unit Symmetry & Normal Oplax Equivalence**: Every foobar monoidal functor
   satisfies `(λ_ (F.obj (𝟙_ C))).inv ≫ (ε ▷ F.obj (𝟙_ C)) = (ρ_ (F.obj (𝟙_ C))).inv ≫ (F.obj (𝟙_ C) ◁ ε)`,
   and whenever `ε` is an isomorphism, foobar monoidal structures correspond canonically
   to normal Mathlib `Functor.OplaxMonoidal` structures.
3. **Cartesian Collapse (`Type u`)**: Every foobar monoidal functor into `(Type u, ×, PUnit)`
   automatically has invertible unit `ε`, hence collapses to a normal oplax monoidal functor.
4. **Linear Dichotomy (`ModuleCat k`)**: Over any field `k`, every foobar monoidal functor
   into `(ModuleCat k, ⊗_k, k)` satisfies either `ε = 0` (forcing `δ (𝟙_ C) X = 0` and
   `δ X (𝟙_ C) = 0`, realized by the zero foobar structure on any functor) or `IsIso ε`
   (normal oplax monoidal functor).
5. **Strict Separation Witness on `(ℕ, ≤, +, 0)`**: The shift functor `n ↦ n + 1` on the
   posetal monoidal category `(ℕ, ≤, +, 0)` admits a non-normal foobar monoidal structure
   (`¬ IsIso ε`), yet admits neither a Mathlib `Functor.LaxMonoidal` nor a Mathlib
   `Functor.OplaxMonoidal` structure.
-/

namespace OMA.S_mo_424472

open CategoryTheory
open scoped MonoidalCategory

universe u₁ v₁ u₂ v₂ u₃ v₃ u

/-- A mixed lax-unit / oplax-tensor (foobar) monoidal structure on a functor `F : C ⥤ D`
between monoidal categories, as defined in MathOverflow 424472. -/
structure FoobarMonoidal
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    (F : C ⥤ D) where
  /-- Lax unit morphism `1_D ⟶ F(1_C)`. -/
  ε : 𝟙_ D ⟶ F.obj (𝟙_ C)
  /-- Oplax tensor comparison `F(X ⊗ Y) ⟶ F(X) ⊗ F(Y)`. -/
  δ : ∀ X Y : C, F.obj (X ⊗ Y) ⟶ F.obj X ⊗ F.obj Y
  /-- Naturality of `δ` in the first argument. -/
  δ_natural_left : ∀ {X Y : C} (f : X ⟶ Y) (X' : C),
    δ X X' ≫ (F.map f ▷ F.obj X') = F.map (f ▷ X') ≫ δ Y X'
  /-- Naturality of `δ` in the second argument. -/
  δ_natural_right : ∀ {X Y : C} (X' : C) (f : X ⟶ Y),
    δ X' X ≫ (F.obj X' ◁ F.map f) = F.map (X' ◁ f) ≫ δ X' Y
  /-- Inverted left unitality square: `F(λ_X⁻¹) ≫ δ_{1,X} = λ_{F(X)}⁻¹ ≫ (ε ▷ F(X))`. -/
  left_unitality : ∀ X : C,
    F.map (λ_ X).inv ≫ δ (𝟙_ C) X = (λ_ (F.obj X)).inv ≫ (ε ▷ F.obj X)
  /-- Inverted right unitality square: `F(ρ_X⁻¹) ≫ δ_{X,1} = ρ_{F(X)}⁻¹ ≫ (F(X) ◁ ε)`. -/
  right_unitality : ∀ X : C,
    F.map (ρ_ X).inv ≫ δ X (𝟙_ C) = (ρ_ (F.obj X)).inv ≫ (F.obj X ◁ ε)
  /-- Oplax coassociativity hexagon. -/
  coassociativity : ∀ X Y Z : C,
    δ (X ⊗ Y) Z ≫ (δ X Y ▷ F.obj Z) ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom =
      F.map (α_ X Y Z).hom ≫ δ X (Y ⊗ Z) ≫ (F.obj X ◁ δ Y Z)

/-- A natural transformation `θ : F ⟶ G` between foobar monoidal functors is a
foobar monoidal natural transformation if it preserves `ε` and `δ`. -/
def IsFoobarNatTrans
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    {F G : C ⥤ D} (SF : FoobarMonoidal F) (SG : FoobarMonoidal G)
    (θ : F ⟶ G) : Prop :=
  (SF.ε ≫ θ.app (𝟙_ C) = SG.ε) ∧
  (∀ X Y : C, SF.δ X Y ≫ (θ.app X ⊗ₘ θ.app Y) = θ.app (X ⊗ Y) ≫ SG.δ X Y)

/-- The posetal monoidal category `(ℕ, ≤, +, 0)`. -/
structure NatAdd where
  val : Nat

instance : Category.{0} NatAdd where
  Hom m n := PLift (m.val ≤ n.val)
  id m := ⟨Nat.le_refl m.val⟩
  comp f g := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance : MonoidalCategoryStruct NatAdd where
  tensorObj m n := ⟨m.val + n.val⟩
  whiskerLeft m _ _ f := ⟨Nat.add_le_add_left f.down m.val⟩
  whiskerRight f n := ⟨Nat.add_le_add_right f.down n.val⟩
  tensorHom f g := ⟨Nat.add_le_add f.down g.down⟩
  tensorUnit := ⟨0⟩
  associator m n k :=
    { hom := ⟨Nat.le_of_eq (Nat.add_assoc m.val n.val k.val)⟩
      inv := ⟨Nat.le_of_eq (Nat.add_assoc m.val n.val k.val).symm⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  leftUnitor m :=
    { hom := ⟨Nat.le_of_eq (Nat.zero_add m.val)⟩
      inv := ⟨Nat.le_of_eq (Nat.zero_add m.val).symm⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }
  rightUnitor m :=
    { hom := ⟨Nat.le_of_eq (Nat.add_zero m.val)⟩
      inv := ⟨Nat.le_of_eq (Nat.add_zero m.val).symm⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }

instance : MonoidalCategory NatAdd where
  tensorHom_def _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- The monotone shift functor `n ↦ n + 1` on `(ℕ, ≤, +, 0)`. -/
def shiftOne : NatAdd ⥤ NatAdd where
  obj n := ⟨n.val + 1⟩
  map f := ⟨Nat.add_le_add_right f.down 1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Complete structural characterization of mixed lax-unit / oplax-tensor (foobar)
monoidal functors (MathOverflow 424472):
1. They form a 2-category with foobar monoidal natural transformations.
2. They satisfy the universal unit symmetry law and coincide with normal oplax monoidal
   functors precisely when `ε` is an isomorphism.
3. Into `(Type u, ×, PUnit)` they automatically collapse to normal oplax monoidal functors.
4. Into `(ModuleCat k, ⊗_k, k)` over any field `k`, they satisfy a sharp dichotomy:
   either `ε = 0` (forcing `δ (𝟙_ C) X = 0` and `δ X (𝟙_ C) = 0`, realized by the zero
   foobar structure on any functor) or `IsIso ε` (normal oplax monoidal).
5. On the posetal monoidal category `(ℕ, ≤, +, 0)`, `shiftOne` (`n ↦ n + 1`) witnesses a
   non-normal foobar monoidal functor that admits neither a lax nor an oplax monoidal
   structure. -/
theorem main :
    -- (1a) Identity foobar monoidal functor
    (∀ (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C],
      ∃ S : FoobarMonoidal (𝟭 C),
        S.ε = 𝟙 (𝟙_ C) ∧ ∀ X Y : C, S.δ X Y = 𝟙 (X ⊗ Y)) ∧
    -- (1b) Composition of foobar monoidal functors
    (∀ (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
       (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]
       (E : Type u₃) [Category.{v₃} E] [MonoidalCategory E]
       (F : C ⥤ D) (G : D ⥤ E)
       (SF : FoobarMonoidal F) (SG : FoobarMonoidal G),
      ∃ SGF : FoobarMonoidal (F ⋙ G),
        SGF.ε = SG.ε ≫ G.map SF.ε ∧
        ∀ X Y : C, SGF.δ X Y = G.map (SF.δ X Y) ≫ SG.δ (F.obj X) (F.obj Y)) ∧
    -- (1c) 2-categorical closure of foobar monoidal natural transformations
    (∀ (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
       (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]
       (E : Type u₃) [Category.{v₃} E] [MonoidalCategory E]
       (F₁ F₂ F₃ : C ⥤ D) (G₁ G₂ : D ⥤ E)
       (SF₁ : FoobarMonoidal F₁) (SF₂ : FoobarMonoidal F₂) (SF₃ : FoobarMonoidal F₃)
       (SG₁ : FoobarMonoidal G₁) (SG₂ : FoobarMonoidal G₂)
       (SGF₁ : FoobarMonoidal (F₁ ⋙ G₁)) (SGF₂ : FoobarMonoidal (F₂ ⋙ G₂)),
      (SGF₁.ε = SG₁.ε ≫ G₁.map SF₁.ε) →
      (∀ X Y, SGF₁.δ X Y = G₁.map (SF₁.δ X Y) ≫ SG₁.δ (F₁.obj X) (F₁.obj Y)) →
      (SGF₂.ε = SG₂.ε ≫ G₂.map SF₂.ε) →
      (∀ X Y, SGF₂.δ X Y = G₂.map (SF₂.δ X Y) ≫ SG₂.δ (F₂.obj X) (F₂.obj Y)) →
      IsFoobarNatTrans SF₁ SF₁ (𝟙 F₁) ∧
      (∀ (θ : F₁ ⟶ F₂) (η : F₂ ⟶ F₃),
        IsFoobarNatTrans SF₁ SF₂ θ → IsFoobarNatTrans SF₂ SF₃ η →
        IsFoobarNatTrans SF₁ SF₃ (θ ≫ η)) ∧
      (∀ (θ : F₁ ⟶ F₂) (η : G₁ ⟶ G₂),
        IsFoobarNatTrans SF₁ SF₂ θ → IsFoobarNatTrans SG₁ SG₂ η →
        IsFoobarNatTrans SGF₁ SGF₂ (θ ◫ η))) ∧
    -- (2a) Universal unit symmetry law
    (∀ (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
       (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]
       (F : C ⥤ D) (S : FoobarMonoidal F),
      (λ_ (F.obj (𝟙_ C))).inv ≫ (S.ε ▷ F.obj (𝟙_ C)) =
        (ρ_ (F.obj (𝟙_ C))).inv ≫ (F.obj (𝟙_ C) ◁ S.ε)) ∧
    -- (2b) Equivalence with normal oplax monoidal functors when ε / η is an isomorphism
    (∀ (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
       (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]
       (F : C ⥤ D),
      (∀ (S : FoobarMonoidal F) [IsIso S.ε],
        ∃ O : F.OplaxMonoidal, O.η = inv S.ε ∧ ∀ X Y, O.δ X Y = S.δ X Y) ∧
      (∀ (O : F.OplaxMonoidal) [IsIso O.η],
        ∃ S : FoobarMonoidal F, S.ε = inv O.η ∧ ∀ X Y, S.δ X Y = O.δ X Y)) ∧
    -- (3) Cartesian collapse in Type u
    (∀ (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
       (F : C ⥤ Type u) (S : FoobarMonoidal F),
      IsIso S.ε) ∧
    -- (4) Linear dichotomy in ModuleCat k over any field k
    (∀ (k : Type u) [Field k]
       (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
       (F : C ⥤ ModuleCat k),
      (∀ (S : FoobarMonoidal F),
        (S.ε = 0 ∧ ∀ X : C, S.δ (𝟙_ C) X = 0 ∧ S.δ X (𝟙_ C) = 0) ∨ IsIso S.ε) ∧
      (∃ S : FoobarMonoidal F, S.ε = 0 ∧ ∀ X Y : C, S.δ X Y = 0)) ∧
    -- (5) Strict separation witness on (ℕ, ≤, +, 0)
    ((∃ S : FoobarMonoidal shiftOne, ¬ IsIso S.ε) ∧
     IsEmpty shiftOne.LaxMonoidal ∧
     IsEmpty shiftOne.OplaxMonoidal) := by
  sorry

end OMA.S_mo_424472
