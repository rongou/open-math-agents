import Mathlib

/-!
# Direct image of an associated line bundle

Source: https://mathoverflow.net/questions/456865
Asker: QU Binggang

The direct image of the line bundle induced by a linearized line bundle on
a projective G-variety is the vector bundle associated to the induced
representation on its global sections. Bundles in the equality are
viewed as their sheaves of sections, and equality means isomorphism.

The opening sentence specifies a linear algebraic group, a curve, and a
projective variety. These are modeled as a smooth affine group of finite
type, an integral separated finite-type scheme of dimension one, and an
integral closed subscheme of a projective space over the field. The same
sentence specifies a G-bundle F and a G-line bundle L. A G-bundle is a right
fppf torsor. The variety has a left action, and the line bundle is a Zariski
locally free rank-one module with a linearization for that action. The
associated scheme in the second paragraph is presented by its product
trivialization after pullback to F. The descent identification is (fg,x)
with (f,gx), and the linearization identifies the corresponding line fibers.
The associated line bundle is presented by the pullback of L in this
trivialization, with the same descent identification.

The sheaf of sections of the bundle associated to H⁰(X,L) is given by
its descent equalizer. A section of the trivial H⁰(X,L)-bundle on F
descends when its evaluations at (fg,x) and (f,gx) agree after applying
the linearization. Here x_*L on Spec k is H⁰(X,L), and evaluation is
the counit of pullback and pushforward. This describes the induced action
without choosing a basis for H⁰(X,L).

Not stated here: the request for a shorter proof or a reference.

For the numerical controls, take X = P¹, with the multiplicative group
acting by z ↦ gz in the affine chart, and L = O(d) with its usual
linearization. The change of torsor frame by g multiplies the coefficient
of z^i by g^i. Checked this coefficient rule against evaluation at gz
in 90 exact rational comparisons, using d from 0 to 3, g in {1, 2, -3/2},
and z in {0, 1/3, -2}. Also checked the zero-section case in 18 comparisons
for d in {-2, -1} at the same g and z.
-/

namespace OMA.S_mo_456865

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry Scheme

universe u

noncomputable scoped instance (S : Scheme.{u}) : CartesianMonoidalCategory (Over S) :=
  Over.cartesianMonoidalCategory S

noncomputable def projectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
    MvPolynomial.gradedAlgebra
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

noncomputable def projectiveSpaceMap (k : Type u) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (.of k) := by
  let R := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  letI : GradedAlgebra R := MvPolynomial.gradedAlgebra
  exact Proj.toSpecZero R ≫ Spec.map (CommRingCat.ofHom (algebraMap k (R 0)))

def IsProjectiveVariety {k : Type u} [Field k] (X : Over (Spec (.of k))) : Prop :=
  IsIntegral X.left ∧
    ∃ (n : ℕ) (i : X.left ⟶ projectiveSpace k n),
      IsClosedImmersion i ∧ i ≫ projectiveSpaceMap k n = X.hom

def IsCurve {S : Scheme.{u}} (C : Over S) : Prop :=
  IsIntegral C.left ∧ IsSeparated C.hom ∧ QuasiCompact C.hom ∧
    LocallyOfFiniteType C.hom ∧ topologicalKrullDim C.left = 1

def IsLineBundle {X : Scheme.{u}} (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty ((Modules.pullback U.ι).obj L ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

section Actions

variable {S : Scheme.{u}}

structure LeftAction (G X : Over S) [GrpObj G] where
  act : G ⊗ X ⟶ X
  one : ∀ {T : Over S} (x : T ⟶ X),
    lift (toUnit T ≫ MonObj.one) x ≫ act = x
  mul : ∀ {T : Over S} (g h : T ⟶ G) (x : T ⟶ X),
    lift (lift g h ≫ MonObj.mul) x ≫ act = lift g (lift h x ≫ act) ≫ act

structure RightAction (G F : Over S) [GrpObj G] where
  act : F ⊗ G ⟶ F
  one : ∀ {T : Over S} (f : T ⟶ F),
    lift f (toUnit T ≫ MonObj.one) ≫ act = f
  mul : ∀ {T : Over S} (f : T ⟶ F) (g h : T ⟶ G),
    lift f (lift g h ≫ MonObj.mul) ≫ act = lift (lift f g ≫ act) h ≫ act

def IsTorsor {G F C : Over S} [GrpObj G] (p : F ⟶ C) (r : RightAction G F) : Prop :=
  Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
    IsPullback (fst F G).left r.act.left p.left p.left

end Actions

section Linearization

variable {S A B X Y : Scheme.{u}}

noncomputable def pullIso (f : A ⟶ B) (g : B ⟶ X) (h : B ⟶ Y)
    {L : X.Modules} {M : Y.Modules}
    (e : (Modules.pullback g).obj L ≅ (Modules.pullback h).obj M) :
    (Modules.pullback (f ≫ g)).obj L ≅ (Modules.pullback (f ≫ h)).obj M :=
  ((Modules.pullbackComp f g).app L).symm ≪≫ (Modules.pullback f).mapIso e ≪≫
    (Modules.pullbackComp f h).app M

variable {G Z : Over S} [GrpObj G]

abbrev LinearizationIso (a : LeftAction G Z) (L : Z.left.Modules) :=
  (Modules.pullback (snd G Z).left).obj L ≅ (Modules.pullback a.act.left).obj L

noncomputable def liftSecondIso {F W T : Over S} (f : T ⟶ F) (x : T ⟶ W)
    (L : W.left.Modules) :
    (Modules.pullback ((lift f x).left ≫ (snd F W).left)).obj L ≅
      (Modules.pullback x.left).obj L :=
  (Modules.pullbackCongr (congrArg (fun t : T ⟶ W => t.left) (lift_snd f x))).app L

noncomputable def actOnFiber (a : LeftAction G Z) {L : Z.left.Modules}
    (e : LinearizationIso a L) {T : Over S} (g : T ⟶ G) (x : T ⟶ Z) :
    (Modules.pullback x.left).obj L ≅
      (Modules.pullback (lift g x ≫ a.act).left).obj L :=
  (liftSecondIso g x L).symm ≪≫ pullIso (lift g x).left (snd G Z).left a.act.left e

def IsLinearization (a : LeftAction G Z) {L : Z.left.Modules}
    (e : LinearizationIso a L) : Prop :=
  (∀ {T : Over S} (x : T ⟶ Z),
    (actOnFiber a e (toUnit T ≫ MonObj.one) x).hom ≫
        ((Modules.pullbackCongr (congrArg (fun f : T ⟶ Z => f.left) (a.one x))).app L).hom =
      𝟙 _) ∧
  (∀ {T : Over S} (g h : T ⟶ G) (x : T ⟶ Z),
    (actOnFiber a e (lift g h ≫ MonObj.mul) x).hom ≫
        ((Modules.pullbackCongr (congrArg (fun f : T ⟶ Z => f.left) (a.mul g h x))).app L).hom =
      (actOnFiber a e h x).hom ≫ (actOnFiber a e g (lift h x ≫ a.act)).hom)

end Linearization

section AssociatedBundles

variable {S : Scheme.{u}} {G F X C : Over S} [GrpObj G]

/-- The two maps identifying (fg,x) with (f,gx). -/
noncomputable def orbitLeft (r : RightAction G F) (X : Over S) :
    (F ⊗ G) ⊗ X ⟶ F ⊗ X :=
  lift (fst (F ⊗ G) X ≫ r.act) (snd (F ⊗ G) X)

noncomputable def orbitRight (F : Over S) (a : LeftAction G X) :
    (F ⊗ G) ⊗ X ⟶ F ⊗ X :=
  lift (fst (F ⊗ G) X ≫ fst F G)
    (lift (fst (F ⊗ G) X ≫ snd F G) (snd (F ⊗ G) X) ≫ a.act)

/-- A presentation of the associated scheme by its pullback to F. -/
structure AssociatedSpace (p : F ⟶ C) (r : RightAction G F) (a : LeftAction G X) where
  Y : Scheme.{u}
  π : Y ⟶ C.left
  quotient : (F ⊗ X).left ⟶ Y
  cartesian : IsPullback (fst F X).left quotient p.left π
  orbit : (orbitLeft r X).left ≫ quotient = (orbitRight F a).left ≫ quotient

noncomputable def orbitFiberIso (r : RightAction G F) (a : LeftAction G X)
    {L : X.left.Modules} (e : LinearizationIso a L) :
    (Modules.pullback ((orbitLeft r X).left ≫ (snd F X).left)).obj L ≅
      (Modules.pullback ((orbitRight F a).left ≫ (snd F X).left)).obj L :=
  liftSecondIso (fst (F ⊗ G) X ≫ r.act) (snd (F ⊗ G) X) L ≪≫
    actOnFiber a e (fst (F ⊗ G) X ≫ snd F G) (snd (F ⊗ G) X) ≪≫
    (liftSecondIso (fst (F ⊗ G) X ≫ fst F G)
      (lift (fst (F ⊗ G) X ≫ snd F G) (snd (F ⊗ G) X) ≫ a.act) L).symm

/-- A presentation of the associated line bundle with its descent identification. -/
structure AssociatedLine {p : F ⟶ C} {r : RightAction G F} {a : LeftAction G X}
    {L : X.left.Modules} (e : LinearizationIso a L) (Y : AssociatedSpace p r a) where
  sheaf : Y.Y.Modules
  line : IsLineBundle sheaf
  trivialization : (Modules.pullback (snd F X).left).obj L ≅
    (Modules.pullback Y.quotient).obj sheaf

def AssociatedLine.IsCompatible {p : F ⟶ C} {r : RightAction G F} {a : LeftAction G X}
    {L : X.left.Modules} {e : LinearizationIso a L} {Y : AssociatedSpace p r a}
    (M : AssociatedLine e Y) : Prop :=
  (pullIso (orbitLeft r X).left (snd F X).left Y.quotient M.trivialization).hom ≫
      ((Modules.pullbackCongr Y.orbit).app M.sheaf).hom =
    (orbitFiberIso r a e).hom ≫
      (pullIso (orbitRight F a).left (snd F X).left Y.quotient M.trivialization).hom

end AssociatedBundles

section GlobalSections

variable {S : Scheme.{u}} {G F X C T : Over S} [GrpObj G]

/-- Evaluation of global sections after a change of base. -/
noncomputable def evaluate (f : T ⟶ F) (x : T ⟶ X) (L : X.left.Modules) :
    (Modules.pullback f.left).obj ((Modules.pullback F.hom).obj
      ((Modules.pushforward X.hom).obj L)) ⟶ (Modules.pullback x.left).obj L :=
  let V := (Modules.pushforward X.hom).obj L
  ((Modules.pullbackComp f.left F.hom).app V).hom ≫
    ((Modules.pullbackCongr (f.w.trans x.w.symm)).app V).hom ≫
    ((Modules.pullbackComp x.left X.hom).app V).inv ≫
    (Modules.pullback x.left).map ((Modules.pullbackPushforwardAdjunction X.hom).counit.app L)

/-- Restrict a family of global sections on F and evaluate it at a family of points of X. -/
noncomputable def evaluatedRestriction (p : F ⟶ C) (f : T ⟶ F) (x : T ⟶ X)
    (L : X.left.Modules) (b : T.left ⟶ C.left) (hb : f.left ≫ p.left = b)
    {N : T.left.Modules} (identify : (Modules.pullback x.left).obj L ⟶ N) :
    (Modules.pushforward p.left).obj ((Modules.pullback F.hom).obj
      ((Modules.pushforward X.hom).obj L)) ⟶ (Modules.pushforward b).obj N :=
  let W := (Modules.pullback F.hom).obj ((Modules.pushforward X.hom).obj L)
  let D := (Modules.pushforward p.left).obj W
  (Modules.pullbackPushforwardAdjunction b).homEquiv D N
    (((Modules.pullbackCongr hb.symm).app D).hom ≫
      ((Modules.pullbackComp f.left p.left).app D).inv ≫
      (Modules.pullback f.left).map ((Modules.pullbackPushforwardAdjunction p.left).counit.app W) ≫
      evaluate f x L ≫ identify)

/-- The O_C-module of sections of the bundle associated to H⁰(X,L). -/
noncomputable def associatedSections (p : F ⟶ C) (r : RightAction G F) (hp : IsTorsor p r)
    (a : LeftAction G X) {L : X.left.Modules} (e : LinearizationIso a L) : C.left.Modules :=
  let q := fst (F ⊗ G) X
  let x := snd (F ⊗ G) X
  let f := q ≫ fst F G
  let fg := q ≫ r.act
  let g := q ≫ snd F G
  let gx := lift g x ≫ a.act
  let b := f.left ≫ p.left
  have hb : fg.left ≫ p.left = b := by
    change (q.left ≫ r.act.left) ≫ p.left = (q.left ≫ (fst F G).left) ≫ p.left
    rw [Category.assoc, Category.assoc, hp.2.2.2.w]
  equalizer
    (evaluatedRestriction p fg x L b hb (𝟙 _))
    (evaluatedRestriction p f gx L b rfl (actOnFiber a e g x).inv)

end GlobalSections

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
      {G C F X : Over (Spec (.of k))} [GrpObj G]
      [IsAffineHom G.hom] [LocallyOfFiniteType G.hom] [Smooth G.hom],
      IsCurve C → IsProjectiveVariety X →
      ∀ (p : F ⟶ C) (r : RightAction G F) (hp : IsTorsor p r)
        (a : LeftAction G X) (L : X.left.Modules),
        IsLineBundle L →
        ∀ (e : LinearizationIso a L), IsLinearization a e →
        ∀ (Y : AssociatedSpace p r a) (M : AssociatedLine e Y),
          M.IsCompatible →
          Nonempty ((Modules.pushforward Y.π).obj M.sheaf ≅ associatedSections p r hp a e) := by
  sorry

end OMA.S_mo_456865
