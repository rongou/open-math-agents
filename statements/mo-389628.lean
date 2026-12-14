import Mathlib
/-! # 2-dimensional adjunctions via co/Cartesian fibrations
https://mathoverflow.net/questions/389628

Strict Cat-enriched case. Laws are written on generalized elements of the hom
categories (functors out of arbitrary test categories).
-/
namespace OMA.S_mo_389628
open CategoryTheory
universe u v w
structure Two (X : Type w) where
  H : X → X → Cat.{v,u}
  id : (x : X) → H x x
  comp : (x y z : X) → (H x y × H y z) ⥤ H x z

def K {P A : Cat.{v,u}} (a : A) : P ⥤ A := (Functor.const P).obj a

def m {X : Type w} (M : Two.{u,v,w} X) {P : Cat.{v,u}} {x y z : X}
    (f : P ⥤ M.H x y) (g : P ⥤ M.H y z) : P ⥤ M.H x z :=
  f.prod' g ⋙ M.comp x y z

structure Laws {X : Type w} (M : Two.{u,v,w} X) : Prop where
  l : ∀ {P : Cat.{v,u}} {x y} (f : P ⥤ M.H x y), m M (K (M.id x)) f = f
  r : ∀ {P : Cat.{v,u}} {x y} (f : P ⥤ M.H x y), m M f (K (M.id y)) = f
  assoc : ∀ {P : Cat.{v,u}} {x y z t} (f : P ⥤ M.H x y) (g : P ⥤ M.H y z) (h : P ⥤ M.H z t), m M (m M f g) h = m M f (m M g h)

def pre {X : Type w} (M : Two.{u,v,w} X) {x y z : X} (a : M.H x y) : M.H y z ⥤ M.H x z := m M (K a) (𝟭 _)
def post {X : Type w} (M : Two.{u,v,w} X) {x y z : X} (a : M.H y z) : M.H x y ⥤ M.H x z := m M (𝟭 _) (K a)

/-- Strict 2-functor between full sub-2-categories with specified object map. -/
structure Act {X : Type w} (M : Two.{u,v,w} X) {S T : Type w} (s : S → X) (t : T → X) (F : S → T) where
  map : ∀ a b, M.H (s a) (s b) ⥤ M.H (t (F a)) (t (F b))
  ids : ∀ (P : Cat.{v,u}) a, K (M.id (s a)) ⋙ map a a = (K (M.id (t (F a))) : P ⥤ _)
  cmp : ∀ {P : Cat.{v,u}} {a b c} (f : P ⥤ M.H (s a) (s b)) (g : P ⥤ M.H (s b) (s c)), m M f g ⋙ map a c = m M (f ⋙ map a b) (g ⋙ map b c)

/-- A strict 2-adjunction: Cat-isomorphisms of hom categories, enriched
natural in both arguments. -/
structure Adj {X : Type w} (M : Two.{u,v,w} X) {C D : Type w} (i : C → X) (j : D → X) (L : C → D) (R : D → C) where
  F : Act M i j L
  G : Act M j i R
  e : ∀ c d, M.H (j (L c)) (j d) ≅ M.H (i c) (i (R d))
  left : ∀ {P : Cat.{v,u}} {a b d} (f : P ⥤ M.H (i a) (i b)) (h : P ⥤ M.H (j (L b)) (j d)), m M (f ⋙ F.map a b) h ⋙ (e a d).hom.toFunctor = m M f (h ⋙ (e b d).hom.toFunctor)
  right : ∀ {P : Cat.{v,u}} {c d e'} (h : P ⥤ M.H (j (L c)) (j d)) (g : P ⥤ M.H (j d) (j e')), m M h g ⋙ (e c e').hom.toFunctor = m M (h ⋙ (e c d).hom.toFunctor) (g ⋙ G.map d e')

/-- The two labels and the absence of backwards arrows specify the strict
projection to the locally discrete interval. Its nonidentity (co)cartesian
lifts have strict enriched factorization properties. -/
theorem main : ∀ {X : Type w} (M : Two.{u,v,w} X) (q : X → Bool), Laws M →
    (∀ x y, q x = true → q y = false → IsEmpty (M.H x y)) →
    let C := {x : X // q x = false}
    let D := {x : X // q x = true}
    ∀ (L : C → D) (R : D → C) (a : ∀ c : C, M.H c.val (L c).val) (b : ∀ d : D, M.H (R d).val d.val),
      (∀ (c : C) (d : D), IsIso (pre M (z := d.val) (a c)).toCatHom) →
      (∀ (c : C) (d : D), IsIso (post M (x := c.val) (b d)).toCatHom) →
      Nonempty (Adj M Subtype.val Subtype.val L R) := by sorry
end OMA.S_mo_389628
