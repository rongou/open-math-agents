import OMAStatements.S_mo_302886
import Mathlib

-- Problem: mo-302886
-- Upstream: https://mathoverflow.net/questions/302886
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_302886
open CategoryTheory OMA.S_mo_302886
universe u v u' v' u'' v'' w

def homToUnit {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {E : Type u''} [Category.{v''} E]
    {J : A ⥤ E} {L : A ⥤ B} {R : B ⥤ E} (h : RelAdjHom J L R) :
    RelAdjUnit J L R where
  unit :=
    { app := fun a => h.homEquiv a (L.obj a) (𝟙 _)
      naturality := by
        intro a b f
        rw [← h.homEquiv_naturality_left]
        change _ = _ ≫ R.map (L.map f)
        rw [← h.homEquiv_naturality_right]
        simp }
  universal := by
    intro a b
    convert (h.homEquiv a b).bijective using 1
    funext f
    rw [← h.homEquiv_naturality_right]
    simp

noncomputable def unitToHom {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {E : Type u''} [Category.{v''} E]
    {J : A ⥤ E} {L : A ⥤ B} {R : B ⥤ E} (h : RelAdjUnit J L R) :
    RelAdjHom J L R where
  homEquiv a b := Equiv.ofBijective _ (h.universal a b)
  homEquiv_naturality_left := by
    intro a' a b f g
    change h.unit.app a' ≫ R.map (L.map f ≫ g) = J.map f ≫ (h.unit.app a ≫ R.map g)
    simp only [Functor.map_comp, ← Category.assoc]
    rw [h.unit.naturality]
    rfl
  homEquiv_naturality_right := by
    intro a b b' g k
    change h.unit.app a ≫ R.map (g ≫ k) = (h.unit.app a ≫ R.map g) ≫ R.map k
    simp

noncomputable def relEquiv {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    {E : Type u''} [Category.{v''} E]
    (J : A ⥤ E) (L : A ⥤ B) (R : B ⥤ E) :
    RelAdjHom J L R ≃ RelAdjUnit J L R where
  toFun := homToUnit
  invFun := unitToHom
  left_inv h := by
    cases h with
    | mk e hl hr =>
      unfold unitToHom
      congr 1
      funext a b
      apply Equiv.ext
      intro f
      change e a (L.obj a) (𝟙 _) ≫ R.map f = e a b f
      rw [← hr]
      simp
  right_inv h := by
    cases h with
    | mk t ht =>
      unfold homToUnit
      congr 1
      ext a
      change t.app a ≫ R.map (𝟙 _) = t.app a
      simp

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]

def transpose (F : B ⥤ P.{w} A) : A ⥤ PSharp.{w} B :=
  epsOp A ⋙ PSharpMap F

def untranspose (G : A ⥤ PSharp.{w} B) : B ⥤ P.{w} A :=
  eta B ⋙ PMap G

def transEquiv : (B ⥤ P.{w} A) ≃ (A ⥤ PSharp.{w} B) where
  toFun := transpose
  invFun := untranspose
  left_inv _ := rfl
  right_inv _ := rfl

def transposeHom {F G : B ⥤ P.{w} A} (α : F ⟶ G) :
    transpose G ⟶ transpose F where
  app a := Quiver.Hom.op
    { app := fun b => (α.app b).app (Opposite.op a)
      naturality := by
        intro b c f
        exact congrArg (fun t => t.app (Opposite.op a)) (α.naturality f) }
  naturality := by
    intro a c f
    apply Quiver.Hom.unop_inj
    apply NatTrans.ext
    funext b
    exact ((α.app b).naturality f.op).symm

def untransposeHom {F G : B ⥤ P.{w} A} (α : transpose G ⟶ transpose F) :
    F ⟶ G where
  app b :=
    { app := fun a => (α.app a.unop).unop.app b
      naturality := by
        intro a c f
        exact congrArg (fun t => t.unop.app b) (α.naturality f.unop).symm }
  naturality := by
    intro b c f
    apply NatTrans.ext
    funext a
    exact (α.app a.unop).unop.naturality f

def transHomEquiv {F G : B ⥤ P.{w} A} :
    (F ⟶ G) ≃ (transEquiv G ⟶ transEquiv F) where
  toFun := transposeHom
  invFun := untransposeHom
  left_inv _ := rfl
  right_inv _ := rfl

end OMA.Aux_mo_302886

open CategoryTheory OMA.S_mo_302886 OMA.Aux_mo_302886 in
theorem OMA.solution : type_of% @OMA.S_mo_302886.main := by
  constructor
  · intro A _ B _ E _ J L R
    exact ⟨relEquiv J L R, fun _ _ => rfl⟩
  · intro A _ B _
    refine ⟨transEquiv, fun {_ _} => transHomEquiv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intros; rfl
