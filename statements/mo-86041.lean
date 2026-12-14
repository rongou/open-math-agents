import Mathlib

namespace OMA.S_mo_86041

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

noncomputable instance (S : Scheme.{u}) : CartesianMonoidalCategory (Over S) :=
  Over.cartesianMonoidalCategory S

/-- The group scheme after extension of its base from S to B. -/
noncomputable def baseGroup {S B : Scheme.{u}} (G : Grp (Over S)) (b : B ⟶ S) :
    Grp (Over B) :=
  (Over.pullback b).mapGrp.obj G

/-- A representable fppf torsor with a left action of H. -/
structure Torsor {B : Scheme.{u}} (H : Grp (Over B)) where
  obj : Mod (Over B) H.X
  flat : Flat obj.X.hom
  surjective : Surjective obj.X.hom
  locallyOfFinitePresentation : LocallyOfFinitePresentation obj.X.hom
  simplyTransitive : IsIso (ModObj.leftSMul H.X obj.X)

/-- The inclusion of the fiber Y over a rational point of X into the product. -/
noncomputable def fiberInclusion {S : Scheme.{u}} (X Y : Over S)
    (s : Over.mk (𝟙 S) ⟶ X) : Y.left ⟶ pullback X.hom Y.hom :=
  pullback.lift (Y.hom ≫ s.left) (𝟙 Y.left) (by simp [Category.assoc])

/-- Restriction of the action to the fiber, using the group G base changed to Y. -/
noncomputable def fiberAction {S B Y : Scheme.{u}} (G : Grp (Over S))
    (b : B ⟶ S) (y : Y ⟶ S) (i : Y ⟶ B) (hi : i ≫ b = y)
    (P : Torsor (baseGroup G b)) :
    ((Over.pullback y).obj G.X ⊗ (Over.pullback i).obj P.obj.X) ⟶
      (Over.pullback i).obj P.obj.X :=
  let groupComparison : (Over.pullback y).obj G.X ⟶ (Over.pullback i).obj (baseGroup G b).X :=
    eqToHom (congrArg (fun f => (Over.pullback f).obj G.X) hi.symm) ≫
      (Over.pullbackComp i b).hom.app G.X
  (groupComparison ⊗ₘ 𝟙 _) ≫
    Functor.LaxMonoidal.μ (Over.pullback i) (baseGroup G b).X P.obj.X ≫
    (Over.pullback i).map (ModObj.smul (M := (baseGroup G b).X) (X := P.obj.X))

/--
MathOverflow question 86041 by unknown.
https://mathoverflow.net/questions/86041

For smooth connected schemes X and Y over an algebraically closed field k,
a finite group scheme G over k, and any two k-rational points of X,
the fibers over those points are isomorphic as G-torsors over Y, naturally
in the G-torsor on the product.

The opening sentence gives smoothness, connectedness, and algebraic closure.
The sentence beginning with You may assume Y is proper makes properness
optional, so this states the question for arbitrary Y in the given range.
The same sentence specifies a finite group scheme and a G-torsor. Here
G acts through its base change, with the representable fppf torsor convention.
For a finite group scheme over a field this also describes fpqc torsors.
The sentence beginning with More precisely specifies rational points and
functoriality with respect to P. Each rational point is a section of X over
Spec k, and the isomorphisms are over Y, G-equivariant, and natural for
equivariant morphisms of torsors. Naturality is for each fixed pair.

Not stated here: the separate question about descent of vector bundles with
trivial fibers, since this statement treats the first part about torsors.

Checks. For coincident rational points the identity satisfies both equations.
For an affine test in characteristic two, the rank-two alpha_2 torsor
z² = xy over the product of two affine lines has fibers z² = 0 and z² = y
at x = 0 and x = 1. At the test point y = epsilon over the dual numbers
over F_2, enumeration gives two lifts for the first fiber and zero for the
second. Over an algebraically closed field of characteristic two the same
obstruction holds, since every square of a dual number is constant.
Zhang gives an example with proper Y in Section 4.
https://arxiv.org/pdf/1206.0440#page=13
-/
theorem main : ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (X Y : Over (Spec (CommRingCat.of k)))
    (hX : Smooth X.hom) (hY : Smooth Y.hom)
    (hcX : ConnectedSpace X.left) (hcY : ConnectedSpace Y.left)
    (G : Grp (Over (Spec (CommRingCat.of k)))) (hG : IsFinite G.X.hom)
    (s s' : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X),
    let b := pullback.snd X.hom Y.hom ≫ Y.hom
    let i := fiberInclusion X Y s
    let j := fiberInclusion X Y s'
    let hi : i ≫ b = Y.hom := by
      dsimp only [i, b, fiberInclusion]
      rw [← Category.assoc, pullback.lift_snd, Category.id_comp]
    let hj : j ≫ b = Y.hom := by
      dsimp only [j, b, fiberInclusion]
      rw [← Category.assoc, pullback.lift_snd, Category.id_comp]
    ∃ e : ∀ P : Torsor (baseGroup G b),
        (Over.pullback i).obj P.obj.X ≅ (Over.pullback j).obj P.obj.X,
      (∀ P, fiberAction G b Y.hom i hi P ≫ (e P).hom =
        (𝟙 _ ⊗ₘ (e P).hom) ≫ fiberAction G b Y.hom j hj P) ∧
      (∀ (P Q : Torsor (baseGroup G b)) (f : P.obj ⟶ Q.obj),
        (Over.pullback i).map f.hom ≫ (e Q).hom =
          (e P).hom ≫ (Over.pullback j).map f.hom) := by
  sorry

end OMA.S_mo_86041
