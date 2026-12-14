import OMAStatements.S_mo_28636
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Yoneda

namespace OMA.P_mo_28636

open CategoryTheory Opposite

private def elementsYonedaToOver {D : Type} [SmallCategory D] (d : D) :
    (yoneda.obj d).Elementsᵒᵖ ⥤ Over d where
  obj x := Over.mk x.unop.2
  map {x y} f := Over.homMk f.unop.1.unop f.unop.2
  map_id x := by ext; rfl
  map_comp f g := by ext; rfl

private def overToElementsYoneda {D : Type} [SmallCategory D] (d : D) :
    Over d ⥤ (yoneda.obj d).Elementsᵒᵖ where
  obj x := op ⟨op x.left, x.hom⟩
  map {x y} f := Quiver.Hom.op ⟨f.left.op, f.w⟩
  map_id x := by apply Quiver.Hom.unop_inj; exact Subtype.ext rfl
  map_comp f g := by apply Quiver.Hom.unop_inj; exact Subtype.ext rfl

private def elementsYonedaEquivOver {D : Type} [SmallCategory D] (d : D) :
    (yoneda.obj d).Elementsᵒᵖ ≌ Over d where
  functor := elementsYonedaToOver d
  inverse := overToElementsYoneda d
  unitIso := NatIso.ofComponents
    (fun x =>
      { hom := Quiver.Hom.op ⟨𝟙 _, Category.id_comp _⟩
        inv := Quiver.Hom.op ⟨𝟙 _, Category.id_comp _⟩
        hom_inv_id := by apply Quiver.Hom.unop_inj; exact Subtype.ext (Category.comp_id _)
        inv_hom_id := by apply Quiver.Hom.unop_inj; exact Subtype.ext (Category.comp_id _) })
    (fun {x y} f => by
      apply Quiver.Hom.unop_inj
      apply Subtype.ext
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
  counitIso := NatIso.ofComponents
    (fun x =>
      { hom := Over.homMk (𝟙 x.left) (Category.id_comp _)
        inv := Over.homMk (𝟙 x.left) (Category.id_comp _)
        hom_inv_id := by ext; exact Category.comp_id _
        inv_hom_id := by ext; exact Category.comp_id _ })
    (fun {x y} f => by
      ext
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp := fun X => by ext; exact Category.comp_id _

end OMA.P_mo_28636

theorem OMA.solution : type_of% @OMA.S_mo_28636.main := by
  open CategoryTheory Opposite in
  intro D _ d
  refine ⟨OMA.P_mo_28636.elementsYonedaEquivOver d, ⟨?_⟩⟩
  exact NatIso.ofComponents
    (fun x => Iso.refl x.unop.1.unop)
    (fun {x y} f => (Category.comp_id _).trans (Category.id_comp _).symm)
