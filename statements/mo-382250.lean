import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.CategoryTheory.Elements

/-!
# QCoh commutes with colimits of prestacks (MO 382250)

Let `C` be a category (e.g. affine schemes), `D` a complete category (e.g. `Cat` or a category
with limits), and `QCoh : Cᵒᵖ ⥤ D` a contravariant functor (sending `S` to `QCoh(S)` with
pullback transition maps).
For any prestack `X : Cᵒᵖ ⥤ Type v`, `qcohPrestack QCoh X` is defined as the right Kan extension
`lim_{(S, x) ∈ X.Elements} QCoh(S)`.
Given a diagram of prestacks `F : I ⥤ (Cᵒᵖ ⥤ Type v)` and a colimit cocone `c : Cocone F`
(`hc : IsColimit c`, so `c.pt ≅ colim F`), we prove:
1. For every object `Z : D` and prestack `X : Cᵒᵖ ⥤ Type v`, cones from `Z` to
   `CategoryOfElements.π X ⋙ QCoh` are in canonical bijection with natural transformations
   `X ⟶ (QCoh ⋙ coyoneda.obj (op Z))`.
2. `qcohPrestack QCoh c.pt` with its restriction cone along `c.ι` is a limit cone (`IsLimit`)
   for the contravariant diagram `i ↦ qcohPrestack QCoh (F.obj i)` on `Iᵒᵖ`, yielding
   `qcohPrestack QCoh c.pt ≅ limit (qcohDiagram QCoh F)`.
-/

namespace OMA.S_mo_382250

open CategoryTheory CategoryTheory.Limits Opposite

universe u v u'

section

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]
  [HasLimitsOfSize.{v, max u v} D]

/-- Right Kan extension `lim_{S → X} QCoh(S)` of `QCoh : Cᵒᵖ ⥤ D` evaluated at a prestack `X`. -/
noncomputable abbrev qcohPrestack (QCoh : Cᵒᵖ ⥤ D) (X : Cᵒᵖ ⥤ Type v) : D :=
  limit (CategoryOfElements.π X ⋙ QCoh)

/-- Restriction morphism `QCoh(Y) ⟶ QCoh(X)` induced by a morphism of prestacks `α : X ⟶ Y`. -/
noncomputable def qcohPullback (QCoh : Cᵒᵖ ⥤ D) {X Y : Cᵒᵖ ⥤ Type v} (α : X ⟶ Y) :
    qcohPrestack QCoh Y ⟶ qcohPrestack QCoh X :=
  limit.lift (CategoryOfElements.π X ⋙ QCoh)
    { pt := qcohPrestack QCoh Y
      π :=
        { app := fun e => limit.π (CategoryOfElements.π Y ⋙ QCoh)
            ((CategoryOfElements.map α).obj e)
          naturality := fun _ _ f => by
            dsimp
            erw [Category.id_comp]
            exact (limit.w (CategoryOfElements.π Y ⋙ QCoh)
              ((CategoryOfElements.map α).map f)).symm } }

/-- Contravariant diagram `i ↦ QCoh(F.obj i)` on `Iᵒᵖ` for a diagram of prestacks `F`. -/
noncomputable def qcohDiagram (QCoh : Cᵒᵖ ⥤ D) {I : Type u} [Category.{v} I]
    (F : I ⥤ (Cᵒᵖ ⥤ Type v)) : Iᵒᵖ ⥤ D where
  obj i := qcohPrestack QCoh (F.obj i.unop)
  map f := qcohPullback QCoh (F.map f.unop)
  map_id i := by
    apply limit.hom_ext
    intro e
    dsimp [qcohPullback]
    rw [limit.lift_π]
    dsimp
    rw [Category.id_comp]
    congr 1
    rcases e with ⟨S, x⟩
    change ⟨S, (F.map (𝟙 i.unop)).app S x⟩ = (⟨S, x⟩ : (F.obj i.unop).Elements)
    rw [Functor.map_id]
    rfl
  map_comp f g := by
    apply limit.hom_ext
    intro e
    dsimp [qcohPullback]
    rw [limit.lift_π]
    dsimp
    rw [Category.assoc, limit.lift_π]
    dsimp
    erw [limit.lift_π]
    dsimp
    congr 1
    rcases e with ⟨S, x⟩
    change ⟨S, (F.map (g.unop ≫ f.unop)).app S x⟩ =
      (⟨S, (F.map f.unop).app S ((F.map g.unop).app S x)⟩ : (F.obj _).Elements)
    rw [Functor.map_comp]
    rfl

/-- Canonical cone from `QCoh(c.pt)` to `qcohDiagram QCoh F` induced by `c : Cocone F`. -/
noncomputable def qcohCoconeCone (QCoh : Cᵒᵖ ⥤ D) {I : Type u} [Category.{v} I]
    {F : I ⥤ (Cᵒᵖ ⥤ Type v)} (c : Cocone F) : Cone (qcohDiagram QCoh F) where
  pt := qcohPrestack QCoh c.pt
  π :=
    { app := fun i => qcohPullback QCoh (c.ι.app i.unop)
      naturality := fun i j f => by
        dsimp [qcohDiagram]
        apply limit.hom_ext
        intro e
        dsimp [qcohPullback]
        rw [Category.id_comp, limit.lift_π]
        dsimp
        rw [Category.assoc, limit.lift_π]
        dsimp
        erw [limit.lift_π]
        dsimp
        congr 1
        rcases e with ⟨S, x⟩
        change ⟨S, (c.ι.app j.unop).app S x⟩ =
          (⟨S, (c.ι.app i.unop).app S ((F.map f.unop).app S x)⟩ : c.pt.Elements)
        have hw := congrArg (fun η : F.obj j.unop ⟶ c.pt => η.app S x) (c.w f.unop)
        exact Sigma.ext rfl (heq_of_eq hw.symm) }

end

/-- Main theorem for MO 382250:
For any `QCoh : Cᵒᵖ ⥤ D` into a complete category `D`:
1. For every `Z : D` and prestack `X : Cᵒᵖ ⥤ Type v`, `(Z ⟶ qcohPrestack QCoh X)` is
   canonically equivalent to `X ⟶ (QCoh ⋙ coyoneda.obj (op Z))`.
2. For any diagram of prestacks `F : I ⥤ (Cᵒᵖ ⥤ Type v)` and colimit cocone `c : Cocone F`,
   `qcohCoconeCone QCoh c` is a limit cone (`Nonempty (IsLimit (qcohCoconeCone QCoh c))`),
   giving a canonical isomorphism `qcohPrestack QCoh c.pt ≅ limit (qcohDiagram QCoh F)`
   compatible with the projections `qcohPullback QCoh (c.ι.app i)`. -/
theorem main :
    ∀ {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v} D]
      [HasLimitsOfSize.{v, max u v} D] [HasLimitsOfSize.{v, u} D] (QCoh : Cᵒᵖ ⥤ D),
    (∀ (Z : D) (X : Cᵒᵖ ⥤ Type v),
      ∃ e : (Z ⟶ qcohPrestack QCoh X) ≃ (X ⟶ (QCoh ⋙ coyoneda.obj (op Z))),
        ∀ (f : Z ⟶ qcohPrestack QCoh X) (S : Cᵒᵖ) (x : X.obj S),
          (e f).app S x = f ≫ limit.π (CategoryOfElements.π X ⋙ QCoh) ⟨S, x⟩) ∧
    (∀ {I : Type u} [Category.{v} I] (F : I ⥤ (Cᵒᵖ ⥤ Type v))
      (c : Cocone F), IsColimit c →
      Nonempty (IsLimit (qcohCoconeCone QCoh c)) ∧
      ∃ iso : qcohPrestack QCoh c.pt ≅ limit (qcohDiagram QCoh F),
        ∀ i : I, iso.hom ≫ limit.π (qcohDiagram QCoh F) (op i) =
          qcohPullback QCoh (c.ι.app i)) := by
  sorry

end OMA.S_mo_382250
