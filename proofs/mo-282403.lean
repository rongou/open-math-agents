import OMAStatements.S_mo_282403
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_282403

section

variable {J : Type u} [Category.{v} J] (F : Jᵒᵖ ⥤ J ⥤ Type (max w u))

private def toCoendObj : (diagram F).Elements → Types.coend F
  | ⟨.left f, x⟩ => Types.coend.ι F f.left ((F.map f.hom.op).app f.left x)
  | ⟨.right j, x⟩ => Types.coend.ι F j x

private lemma toCoendObj_map {a b : (diagram F).Elements} (g : a ⟶ b) :
    toCoendObj F a = toCoendObj F b := by
  rcases a with ⟨ca, xa⟩
  rcases b with ⟨cb, xb⟩
  rcases g with ⟨g, hg⟩
  change WalkingMultispan.Hom ca cb at g
  cases g with
  | id _ =>
    obtain rfl : xb = (diagram F).map (WalkingMultispan.Hom.id ca) xa := hg.symm
    simp [diagram]
  | fst f =>
    obtain rfl : xb = (diagram F).map (WalkingMultispan.Hom.fst f) xa := hg.symm
    rfl
  | snd f =>
    obtain rfl : xb = (diagram F).map (WalkingMultispan.Hom.snd f) xa := hg.symm
    exact ConcreteCategory.congr_hom (Types.coend.condition f.hom) xa

private def toCoendFunctor : (diagram F).Elements ⥤ Discrete (Types.coend F) where
  obj x := Discrete.mk (toCoendObj F x)
  map g := Discrete.eqToHom (toCoendObj_map F g)

private def toCoend :
    CategoryTheory.ConnectedComponents (diagram F).Elements → Types.coend F :=
  CategoryTheory.ConnectedComponents.liftFunctor _ (toCoendFunctor F)

private def ofCoend :
    Types.coend F → CategoryTheory.ConnectedComponents (diagram F).Elements :=
  Quot.lift (fun ⟨j, x⟩ => CategoryTheory.ConnectedComponents.mk (diagonal F j x)) fun _ _ h => by
    cases h with
    | mk f x =>
      apply Quotient.sound
      let a : (diagram F).Elements := ⟨.left (Arrow.mk f), x⟩
      let h₁ : a.1 ⟶ (diagonal F _ ((F.map f.op).app _ x)).1 :=
        WalkingMultispan.Hom.fst (J := multispanShapeCoend _) (Arrow.mk f)
      let h₂ : a.1 ⟶ (diagonal F _ ((F.obj _).map f x)).1 :=
        WalkingMultispan.Hom.snd (J := multispanShapeCoend _) (Arrow.mk f)
      let g₁ : a ⟶ diagonal F _ ((F.map f.op).app _ x) := ⟨h₁, rfl⟩
      let g₂ : a ⟶ diagonal F _ ((F.obj _).map f x) := ⟨h₂, rfl⟩
      exact Zigzag.of_inv_hom g₁ g₂

private def coendEquiv :
    CategoryTheory.ConnectedComponents (diagram F).Elements ≃ Types.coend F where
  toFun := toCoend F
  invFun := ofCoend F
  left_inv z := by
    induction z using Quotient.inductionOn' with
    | h a =>
      rcases a with ⟨c | c, x⟩
      · change CategoryTheory.ConnectedComponents.mk (diagonal F c.left _) =
          CategoryTheory.ConnectedComponents.mk ⟨.left c, x⟩
        apply Quotient.sound
        exact Zigzag.of_inv ⟨WalkingMultispan.Hom.fst c, rfl⟩
      · rfl
  right_inv y := by
    induction y using Quot.ind with
    | _ p =>
      rcases p with ⟨j, x⟩
      rfl

end

end OMA.S_mo_282403

theorem OMA.solution : type_of% @OMA.S_mo_282403.main := by
  intro J _ F
  refine ⟨OMA.S_mo_282403.coendEquiv F, fun j x => rfl⟩
