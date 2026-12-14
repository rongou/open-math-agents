import Mathlib.CategoryTheory.Functor.Category
import Mathlib.CategoryTheory.Types.Basic

/-!
Formalization of MathOverflow 302886:
What if adjoints are just too big to give unit and counit?

We formalize both complementary solutions to the size obstruction in the
contravariant presheaf adjunction P^sharp -| P on Cat:
1. Abstractly (for general categories / Yoneda structures with a small-object
   inclusion J : A ⥤ E): a J-relative left adjunction L -|_J R is equivalent
   to a one-sided relative unit eta : J ⟶ L ⋙ R satisfying a universal
   bijection property, eliminating the need to form L ⋙ R or a counit.
2. Concretely on universe-stratified categories: for P A := Aᵒᵖ ⥤ Type w and
   PSharp B := (B ⥤ Type w)ᵒᵖ, the cartesian transposition
   (B ⥤ P A) ≃ (A ⥤ PSharp B)ᵒᵖ is a contravariant equivalence of functor
   categories, and the stratified evaluation functors eta_B : B ⥤ P (PSharp B)
   and epsOp_A : A ⥤ PSharp (P A) are legitimate and satisfy both exact
   transposition-recovery formulas and both zig-zag triangle identities.
-/

namespace OMA.S_mo_302886

open CategoryTheory

/-- Hom-set formulation of a J-relative left adjunction L -|_J R. -/
structure RelAdjHom.{u, v, u', v', u'', v''}
    {A : Type u} [Category.{v} A]
    {B : Type u'} [Category.{v'} B]
    {E : Type u''} [Category.{v''} E]
    (J : A ⥤ E) (L : A ⥤ B) (R : B ⥤ E) where
  homEquiv : ∀ (a : A) (b : B), (L.obj a ⟶ b) ≃ (J.obj a ⟶ R.obj b)
  homEquiv_naturality_left : ∀ {a' a : A} {b : B} (f : a' ⟶ a) (g : L.obj a ⟶ b),
    homEquiv a' b (L.map f ≫ g) = J.map f ≫ homEquiv a b g
  homEquiv_naturality_right : ∀ {a : A} {b b' : B} (g : L.obj a ⟶ b) (h : b ⟶ b'),
    homEquiv a b' (g ≫ h) = homEquiv a b g ≫ R.map h

/-- One-sided relative unit formulation of L -|_J R, requiring neither L ⋙ R nor a counit. -/
structure RelAdjUnit.{u, v, u', v', u'', v''}
    {A : Type u} [Category.{v} A]
    {B : Type u'} [Category.{v'} B]
    {E : Type u''} [Category.{v''} E]
    (J : A ⥤ E) (L : A ⥤ B) (R : B ⥤ E) where
  unit : J ⟶ L ⋙ R
  universal : ∀ (a : A) (b : B),
    Function.Bijective (fun f : L.obj a ⟶ b => unit.app a ≫ R.map f)

/-- Presheaf category P A = [Aᵒᵖ, Set_w] in a stratified universe. -/
abbrev P.{w, u, v} (A : Type u) [Category.{v} A] : Type (max u v (w + 1)) :=
  Aᵒᵖ ⥤ Type w

/-- Opposite copresheaf category P^sharp B = [B, Set_w]ᵒᵖ in a stratified universe. -/
abbrev PSharp.{w, u, v} (B : Type u) [Category.{v} B] : Type (max u v (w + 1)) :=
  (B ⥤ Type w)ᵒᵖ

/-- Action of P on a functor H : X ⥤ Y, contravariantly via precomposition with Hᵒᵖ. -/
def PMap.{w, u, v, u', v'} {X : Type u} [Category.{v} X] {Y : Type u'} [Category.{v'} Y]
    (H : X ⥤ Y) : P.{w, u', v'} Y ⥤ P.{w, u, v} X where
  obj F := H.op ⋙ F
  map α :=
    { app := fun x => α.app (H.op.obj x)
      naturality := fun _ _ f => α.naturality (H.op.map f) }

/-- Action of P^sharp on a functor H : X ⥤ Y, contravariantly via opposite precomposition. -/
def PSharpMap.{w, u, v, u', v'} {X : Type u} [Category.{v} X] {Y : Type u'} [Category.{v'} Y]
    (H : X ⥤ Y) : PSharp.{w, u', v'} Y ⥤ PSharp.{w, u, v} X where
  obj F := Opposite.op (H ⋙ F.unop)
  map α := Quiver.Hom.op
    { app := fun x => α.unop.app (H.obj x)
      naturality := fun _ _ f => α.unop.naturality (H.map f) }

/-- Stratified unit eta_B : B ⥤ P (PSharp B), sending b to evaluation at b. -/
def eta.{w, u, v} (B : Type u) [Category.{v} B] :
    B ⥤ P.{w, max u v (w + 1), max u w} (PSharp.{w, u, v} B) where
  obj b :=
    { obj := fun Γ => Γ.unop.unop.obj b
      map := fun α => α.unop.unop.app b }
  map f :=
    { app := fun Γ => Γ.unop.unop.map f }

/-- Stratified opposite counit epsOp_A : A ⥤ PSharp (P A), sending a to evaluation at op a. -/
def epsOp.{w, u, v} (A : Type u) [Category.{v} A] :
    A ⥤ PSharp.{w, max u v (w + 1), max u w} (P.{w, u, v} A) where
  obj a := Opposite.op
    { obj := fun Γ => Γ.obj (Opposite.op a)
      map := fun α => α.app (Opposite.op a) }
  map f := Quiver.Hom.op
    { app := fun Γ => Γ.map f.op }

universe u v u' v' u'' v'' w

/--
Main theorem for MO 302886:
1. Abstract relative adjunction resolution: for any categories A, B, E and functors
   J : A ⥤ E, L : A ⥤ B, R : B ⥤ E, hom-set relative adjunctions L -|_J R are in
   canonical bijection with one-sided relative units eta : J ⟶ L ⋙ R whose induced
   map f ↦ eta_a ≫ R f is bijective, with unit given by eta_a = homEquiv (𝟙 (L a)).
2. Concrete universe-stratified resolution for P^sharp -| P on Cat:
   (a) For any categories A and B, there is a cartesian transposition bijection
       Phi : (B ⥤ P A) ≃ (A ⥤ PSharp B) and contravariant bijections on natural
       transformations (F ⟶ G) ≃ (Phi G ⟶ Phi F) preserving identities and composition,
       with ((Phi F).obj a).unop.obj b = (F.obj b).obj (Opposite.op a).
   (b) Transposition is recovered from eta_B and epsOp_A via
       eta B ⋙ PMap (Phi F) = F and epsOp A ⋙ PSharpMap (Phi.symm G) = G.
   (c) Both zig-zag triangle identities hold strictly in the stratified universe:
       eta (P A) ⋙ PMap (epsOp A) = 𝟭 (P A) and
       epsOp (PSharp B) ⋙ PSharpMap (eta B) = 𝟭 (PSharp B).
-/
theorem main :
    (∀ {A : Type u} [Category.{v} A]
       {B : Type u'} [Category.{v'} B]
       {E : Type u''} [Category.{v''} E]
       (J : A ⥤ E) (L : A ⥤ B) (R : B ⥤ E),
       ∃ e : RelAdjHom J L R ≃ RelAdjUnit J L R,
         ∀ (h : RelAdjHom J L R) (a : A),
           (e h).unit.app a = h.homEquiv a (L.obj a) (𝟙 (L.obj a))) ∧
    (∀ (A : Type u) [Category.{v} A] (B : Type u') [Category.{v'} B],
       ∃ (Phi : (B ⥤ P.{w, u, v} A) ≃ (A ⥤ PSharp.{w, u', v'} B))
         (PhiHom : ∀ {F G : B ⥤ P.{w, u, v} A}, (F ⟶ G) ≃ (Phi G ⟶ Phi F)),
         (∀ (F : B ⥤ P.{w, u, v} A) (a : A) (b : B),
           ((Phi F).obj a).unop.obj b = (F.obj b).obj (Opposite.op a)) ∧
         (∀ (F : B ⥤ P.{w, u, v} A), PhiHom (𝟙 F) = 𝟙 (Phi F)) ∧
         (∀ {F G H : B ⥤ P.{w, u, v} A} (α : F ⟶ G) (β : G ⟶ H),
           PhiHom (α ≫ β) = PhiHom β ≫ PhiHom α) ∧
         (∀ (F : B ⥤ P.{w, u, v} A), eta.{w, u', v'} B ⋙ PMap.{w} (Phi F) = F) ∧
         (∀ (G : A ⥤ PSharp.{w, u', v'} B), epsOp.{w, u, v} A ⋙ PSharpMap.{w} (Phi.symm G) = G) ∧
         (eta.{w} (P.{w, u, v} A) ⋙ PMap.{w} (epsOp.{w, u, v} A) = 𝟭 (P.{w, u, v} A)) ∧
         (epsOp.{w} (PSharp.{w, u', v'} B) ⋙ PSharpMap.{w} (eta.{w, u', v'} B) =
           𝟭 (PSharp.{w, u', v'} B))) := by
  sorry

end OMA.S_mo_302886
