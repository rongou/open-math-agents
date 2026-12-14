import Mathlib

namespace OMA.S_mo_163492

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable abbrev ComplexBase : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℂ))

abbrev SchemePresheaf := Scheme.{u}ᵒᵖ ⥤ Type u

abbrev SchemeYoneda : Scheme.{u} ⥤ SchemePresheaf.{u} := yoneda

abbrev AlgebraicSpaceAtlas {U : Scheme.{u}} {M : SchemePresheaf.{u}}
    (a : SchemeYoneda.obj U ⟶ M) : Prop :=
  MorphismProperty.presheaf (@Etale : MorphismProperty Scheme.{u}) a ∧
    Presheaf.IsLocallySurjective Scheme.etaleTopology a

/-- An algebraic space on the big étale site of schemes. -/
structure AlgebraicSpace where
  presheaf : SchemePresheaf.{u}
  isSheaf : Presheaf.IsSheaf Scheme.etaleTopology presheaf
  diagonal : SchemeYoneda.relativelyRepresentable (Limits.diag presheaf)
  atlas : ∃ (U : Scheme.{u}) (a : SchemeYoneda.obj U ⟶ presheaf),
    AlgebraicSpaceAtlas a

/-- An internal groupoid in schemes over the complex numbers. Multiplication
takes the first arrow followed by the second. -/
structure EtaleGroupoid where
  U : Scheme.{u}
  R : Scheme.{u}
  base : U ⟶ ComplexBase.{u}
  src : R ⟶ U
  tgt : R ⟶ U
  over_base : src ≫ base = tgt ≫ base
  unit : U ⟶ R
  inv : R ⟶ R
  mul : pullback tgt src ⟶ R
  unit_src : unit ≫ src = 𝟙 U
  unit_tgt : unit ≫ tgt = 𝟙 U
  inv_src : inv ≫ src = tgt
  inv_tgt : inv ≫ tgt = src
  mul_src : mul ≫ src = pullback.fst tgt src ≫ src
  mul_tgt : mul ≫ tgt = pullback.snd tgt src ≫ tgt
  unit_left : pullback.lift (src ≫ unit) (𝟙 R)
      (show (src ≫ unit) ≫ tgt = 𝟙 R ≫ src by simp [Category.assoc, unit_tgt]) ≫ mul = 𝟙 R
  unit_right : pullback.lift (𝟙 R) (tgt ≫ unit)
      (show 𝟙 R ≫ tgt = (tgt ≫ unit) ≫ src by simp [Category.assoc, unit_src]) ≫ mul = 𝟙 R
  inverse_right : pullback.lift (𝟙 R) inv
      (show 𝟙 R ≫ tgt = inv ≫ src by simp [inv_src]) ≫ mul = src ≫ unit
  inverse_left : pullback.lift inv (𝟙 R)
      (show inv ≫ tgt = 𝟙 R ≫ src by simp [inv_tgt]) ≫ mul = tgt ≫ unit
  associative : ∀ {T : Scheme.{u}} (a b c : T ⟶ R)
      (hab : a ≫ tgt = b ≫ src) (hbc : b ≫ tgt = c ≫ src),
    pullback.lift (pullback.lift a b hab ≫ mul) c
        (by rw [Category.assoc, mul_tgt, pullback.lift_snd_assoc]; exact hbc) ≫ mul =
      pullback.lift a (pullback.lift b c hbc ≫ mul)
        (by rw [Category.assoc, mul_src, pullback.lift_fst_assoc]; exact hab) ≫ mul
  src_etale : Etale src
  tgt_etale : Etale tgt
  separated : IsProper (pullback.lift src tgt over_base)
  smooth : Smooth base
  finiteType : LocallyOfFiniteType base ∧ QuasiCompact base

/-- A functor of presentations over the complex numbers. -/
structure PresentationMap (X Y : EtaleGroupoid.{u}) where
  obj : X.U ⟶ Y.U
  arr : X.R ⟶ Y.R
  over_base : obj ≫ Y.base = X.base
  src_eq : arr ≫ Y.src = X.src ≫ obj
  tgt_eq : arr ≫ Y.tgt = X.tgt ≫ obj
  unit_eq : X.unit ≫ arr = obj ≫ Y.unit
  mul_eq : X.mul ≫ arr =
    pullback.lift (pullback.fst X.tgt X.src ≫ arr) (pullback.snd X.tgt X.src ≫ arr)
      (by simp only [Category.assoc, tgt_eq, src_eq, pullback.condition_assoc]) ≫ Y.mul

/-- The two coarse moduli properties, expressed on an étale presentation. -/
def IsCoarse (X : EtaleGroupoid.{u}) (M : AlgebraicSpace.{u})
    (q : SchemeYoneda.obj X.U ⟶ M.presheaf) : Prop :=
  SchemeYoneda.map X.src ≫ q = SchemeYoneda.map X.tgt ≫ q ∧
  (∀ (Z : AlgebraicSpace.{u}) (a : SchemeYoneda.obj X.U ⟶ Z.presheaf),
    SchemeYoneda.map X.src ≫ a = SchemeYoneda.map X.tgt ≫ a →
      ∃! b : M.presheaf ⟶ Z.presheaf, q ≫ b = a) ∧
  ∀ (K : Type u) [Field K] [IsAlgClosed K],
    (let T := Spec (CommRingCat.of K)
     let qK := q.app (op T)
     Function.Surjective qK ∧
     ∀ x y : T ⟶ X.U, qK x = qK y ↔
       ∃ r : T ⟶ X.R, r ≫ X.src = x ∧ r ≫ X.tgt = y)

/-- The geometric-fiber criterion for quasi-finiteness of a scheme morphism. -/
def SchemeQuasiFinite {U V : Scheme.{u}} (f : U ⟶ V) : Prop :=
  LocallyOfFiniteType f ∧ QuasiCompact f ∧
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ V),
    Finite {x : Spec (CommRingCat.of K) ⟶ U // x ≫ f = y}

/-- Over every affine scheme in the target, the base change admits a
surjective étale scheme chart that is quasi-finite over that affine. -/
def SpaceQuasiFinite {M N : AlgebraicSpace.{u}} (g : M.presheaf ⟶ N.presheaf) : Prop :=
  ∀ (T : Scheme.{u}) [IsAffine T] (y : SchemeYoneda.obj T ⟶ N.presheaf),
    ∃ (U : Scheme.{u}) (a : SchemeYoneda.obj U ⟶ pullback g y),
      AlgebraicSpaceAtlas a ∧
      ∃ p : U ⟶ T, SchemeYoneda.map p = a ≫ pullback.snd g y ∧ SchemeQuasiFinite p

/-- This scheme is the pullback of the two scheme charts over the target stack.
Its map to the target chart tests quasi-finiteness étale locally. -/
def StackQuasiFinite {X Y : EtaleGroupoid.{u}} (f : PresentationMap X Y) : Prop :=
  SchemeQuasiFinite (pullback.snd f.obj Y.src ≫ Y.tgt)

/--
https://mathoverflow.net/questions/163492, asked by Ledumdi.

A morphism of smooth separated finite-type Deligne–Mumford stacks over the
complex numbers is quasi-finite if the induced morphism of coarse moduli
spaces is quasi-finite.

The sentence defining a nice stack supplies smoothness, separatedness, and
finite type. The étale-locality sentence supplies the convention for
quasi-finiteness of stack morphisms. An étale groupoid presents each stack.
The source atlas may be chosen after the morphism and the target atlas, so
the morphism is represented by a functor of groupoids. The two atlases
pull back over the target stack to the scheme of pairs consisting of a
source chart point and an arrow from its image to a target chart point.
Quasi-finiteness is tested on the projection of that scheme to the target
chart. All the stack charts can be chosen of finite type over the base.
For schemes, quasi-finiteness uses finite type and finite geometric fibers.
The coarse spaces are algebraic spaces with the usual universal property
and bijection on geometric isomorphism classes. Their structure maps to
the complex base are determined by the universal property.

Not stated here: The conditional quotient and scheme restrictions are
fallback hypotheses. The closing counterexample suggestion depends on a
negative answer to the main question.

Numerical checks used the map 0, 0, 0, 1 on finite discrete schemes with
identity groupoids. Both the coarse and chart fiber counts were 3 and 1.
For the identity of the classifying stack of a cyclic group of order
1, 2, 3, or 5, the coarse fiber count was 1 and the chart fiber count
was respectively 1, 2, 3, or 5.
-/
theorem main : ∀ (X Y : EtaleGroupoid.{u}) (f : PresentationMap X Y)
    (M N : AlgebraicSpace.{u}) (qX : SchemeYoneda.obj X.U ⟶ M.presheaf)
    (qY : SchemeYoneda.obj Y.U ⟶ N.presheaf) (g : M.presheaf ⟶ N.presheaf)
    (hX : IsCoarse X M qX) (hY : IsCoarse Y N qY)
    (induced : qX ≫ g = SchemeYoneda.map f.obj ≫ qY) (hg : SpaceQuasiFinite g),
    StackQuasiFinite f := by
  sorry

end OMA.S_mo_163492
