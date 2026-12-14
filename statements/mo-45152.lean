import Mathlib

/-!
# A two-extension in a localization of a bounded homotopy category

Source: https://mathoverflow.net/questions/45152

Take the additive category of cochain complexes of rational vector spaces.
There are two maps of this category whose cones generate a thick subcategory
of its bounded homotopy category and whose Verdier localization has a
nonzero map from a twice-shifted stalk to a stalk.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex CochainComplex
open scoped ZeroObject

noncomputable section

namespace OMA.S_mo_45152

abbrev B := CochainComplex (ModuleCat.{0} ℚ) ℤ
abbrev H := HomotopyCategory B (ComplexShape.up ℤ)
abbrev q : CochainComplex B ℤ ⥤ H := HomotopyCategory.quotient _ _

/-- Boundedness concerns the outer complex, whose terms belong to the additive category B. -/
def bounded : ObjectProperty H :=
  fun K => ∃ lo hi : ℤ, ∀ i : ℤ, (i < lo ∨ hi < i) → IsZero (K.as.X i)

instance : bounded.ContainsZero where
  exists_zero := ⟨q.obj 0, q.map_isZero (isZero_zero _), 0, 0,
    fun i _ => (eval B (ComplexShape.up ℤ) i).map_isZero (isZero_zero _)⟩

instance : bounded.IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨by
    intro K hK
    obtain ⟨C, rfl⟩ := K.quotient_obj_surjective
    obtain ⟨lo, hi, h⟩ := hK
    rw [ObjectProperty.prop_shift_iff, HomotopyCategory.shift_quotient_obj]
    refine ⟨lo - n, hi - n, fun i hi' => ?_⟩
    change IsZero ((C⟦n⟧).X i)
    exact (CochainComplex.shiftFunctorObjXIso C n i (i+n) rfl).isZero_iff.mpr
      (h (i+n) (by omega))⟩

instance : bounded.IsTriangulatedClosed₃ where
  ext₃' T hT h₁ h₂ := by
    obtain ⟨a, b, hab⟩ := h₁
    obtain ⟨c, e, hce⟩ := h₂
    obtain ⟨f : T.obj₁.as ⟶ T.obj₂.as, hf⟩ := q.map_surjective T.mor₁
    refine ⟨q.obj (mappingCone f), ⟨min (a-1) c, max (b-1) e, fun i hi => ?_⟩, ?_⟩
    · apply (mappingCone.isZero_X_iff f i).2
      exact ⟨hab (i+1) (by omega), hce i (by omega)⟩
    · exact ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ T _ hT
        (HomotopyCategory.mappingCone_triangleh_distinguished f)
        (Iso.refl _) (Iso.refl _) (by
          exact (Category.comp_id T.mor₁).trans
            (hf.symm.trans (Category.id_comp (q.map f)).symm)))⟩

instance : bounded.IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

abbrev Kb := bounded.FullSubcategory

def stalk (i : ℤ) (A : B) : Kb :=
  ⟨q.obj ((HomologicalComplex.single B (ComplexShape.up ℤ) i).obj A),
    i, i, fun j hj => isZero_single_obj_X _ _ _ _ (by omega)⟩

/-- The objects occurring as the third terms of distinguished triangles on either given map. -/
def cones {A₁ D₁ A₂ D₂ : B} (f₁ : A₁ ⟶ D₁) (f₂ : A₂ ⟶ D₂) :
    ObjectProperty Kb := fun C =>
  (∃ (g : stalk 0 D₁ ⟶ C) (h : C ⟶ (stalk 0 A₁)⟦(1 : ℤ)⟧),
    Triangle.mk (show stalk 0 A₁ ⟶ stalk 0 D₁ from
      ObjectProperty.homMk (q.map ((HomologicalComplex.single B (ComplexShape.up ℤ) 0).map f₁))) g h ∈
        distTriang Kb) ∨
  (∃ (g : stalk 0 D₂ ⟶ C) (h : C ⟶ (stalk 0 A₂)⟦(1 : ℤ)⟧),
    Triangle.mk (show stalk 0 A₂ ⟶ stalk 0 D₂ from
      ObjectProperty.homMk (q.map ((HomologicalComplex.single B (ComplexShape.up ℤ) 0).map f₂))) g h ∈
        distTriang Kb)

instance {A₁ D₁ A₂ D₂ : B} (f₁ : A₁ ⟶ D₁) (f₂ : A₂ ⟶ D₂) :
    (cones f₁ f₂).Nonempty := by
  let f : stalk 0 A₁ ⟶ stalk 0 D₁ :=
    ObjectProperty.homMk (q.map ((HomologicalComplex.single B (ComplexShape.up ℤ) 0).map f₁))
  obtain ⟨Z, g, h, ht⟩ := distinguished_cocone_triangle f
  exact ⟨Z, Or.inl ⟨g, h, ht⟩⟩

theorem main :
    ∃ (D₁ D₂ X Y : B),
    let P := (cones (0 : (0 : B) ⟶ D₁) (0 : (0 : B) ⟶ D₂)).triangEnvelope
    ∃ f : P.trW.Q.obj ((stalk 0 X)⟦(2 : ℤ)⟧) ⟶ P.trW.Q.obj (stalk 0 Y), f ≠ 0 := by
  sorry

end OMA.S_mo_45152
