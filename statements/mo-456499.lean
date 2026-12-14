import Mathlib

/-!
# Is the GIT quotient of a finite map of varieties again a finite map?

Source: https://mathoverflow.net/questions/456499
Asker: Joe Silverman
Credit: @evnsnclr

Question 1 asks whether a finite equivariant morphism of quasi-projective varieties over
an algebraically closed field of characteristic zero induces a finite morphism on the
GIT quotients when the whole of each variety is stable.

Not stated here: Question 2 asks for additional conditions in the event of a negative
answer. The request for a reference or proof sketch is also omitted.

The phrase quasi-projective varieties over K uses the convention of integral
K-schemes admitting a K-immersion into finite-dimensional projective space.
For reductive group over K we use the characteristic-zero equivalent condition
of linear reductivity, expressed by a normalized translation-invariant K-linear
functional on the coordinate ring of a smooth affine algebraic K-group.
This convention allows disconnected groups.

The clause that every point is in the GIT stable locus is expressed using
the geometric quotient on that locus. We use stability with finite
stabilizers, called proper stability in older GIT terminology. The quotient
map is affine and surjective, its geometric fibers are single orbits, and
its regular functions are the invariant regular functions upstairs.
The quotient varieties are quasi-projective by Mumford, Fogarty and Kirwan,
Geometric Invariant Theory, Theorem 1.10. Universal openness follows from
universal submersiveness and openness of saturation under a smooth group
action. See Rydh, Existence and properties of geometric quotients.
https://arxiv.org/abs/0708.3333
The quotient maps and the commuting square encode the induced morphism on the
GIT quotient varieties. To read the clause that f respects the linearizations,
one can recover compatible choices of linearizations from these quotient data.
Choose an ample line bundle on the target quotient and pull it back first to Y
and then along f to X, with the canonical equivariant structures. Nonvanishing
opens of invariant sections obtained from the target quotient are affine on Y
by affineness of the quotient and affine on X by finiteness of f. The orbit
and stabilizer conditions give stability on those opens. Thus the quotient
description eliminates the auxiliary line bundles while retaining compatible
choices. The quotient description in terms of an ample bundle pulled back
from the quotient is also discussed in section 1 of Simpson,
Moduli of representations of the fundamental group of a smooth projective variety I,
https://www.numdam.org/article/PMIHES_1994__79__47_0.pdf#page=16.

Friedrich Knop gives the affine Reynolds-operator argument.
https://mathoverflow.net/posts/comments/1182284
For an affine open in the target quotient, its preimage in Y is affine,
as is the further preimage in X. The latter is saturated for the source
quotient. Its quotient is affine by the affine invariant-ring construction,
so these opens give the local reduction to Knop's argument.

Numerical controls used exact rational arithmetic. For the sign action on
the multiplicative group with quotient t ↦ t² and finite map t ↦ t³,
we compared the two composites at five points and compared equality of
quotient values with membership in the same orbit for all 25 pairs.
For the multiplicative action on the first factor of Gₘ × ℙ¹, we used the
finite map squaring the two projective coordinates and the quotient
projection to ℙ¹. We checked equivariance and commutativity on 100 input
triples and compared the square map with its formula in both affine charts,
including inputs at zero and infinity.
-/

namespace OMA.S_mo_456499

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry

universe u

abbrev OverField (K : Type u) [Field K] := Over (Spec (CommRingCat.of K))

noncomputable def projectiveSpace (K : Type u) [Field K] (n : ℕ) : OverField K :=
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := K)
  let constants : K →+* grading 0 :=
    { toFun := fun k => ⟨MvPolynomial.C k, MvPolynomial.isHomogeneous_C _ k⟩
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b) }
  Over.mk (Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom constants))

def IsQuasiProjectiveVariety {K : Type u} [Field K] (X : OverField K) : Prop :=
  IsIntegral X.left ∧ ∃ (n : ℕ) (i : X ⟶ projectiveSpace K n), IsImmersion i.left

abbrev RationalPoint {K : Type u} [Field K] (X : OverField K) :=
  (𝟙_ (OverField K)) ⟶ X

noncomputable def rightTranslation {K : Type u} [Field K] {G : OverField K}
    [GrpObj G] (g : RationalPoint G) : G ⟶ G :=
  lift (𝟙 G) (toUnit G ≫ g) ≫ MonObj.mul

def IsLinearlyReductive {K : Type u} [Field K] (G : OverField K) [GrpObj G] : Prop :=
  IsAffine G.left ∧ Smooth G.hom ∧
    let A := ((algΓ (CommRingCat.of K)).obj G).unop
    ∃ average : A →ₗ[K] K, average 1 = 1 ∧
      ∀ (g : RationalPoint G) (a : A),
        average (((algΓ (CommRingCat.of K)).map (rightTranslation g)).unop.hom a) =
          average a

noncomputable def extensionSpectrum {K : Type u} [Field K] (L : Type u)
    [Field L] [Algebra K L] : OverField K :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))

def InvariantOnOpen {K : Type u} [Field K] {G X Q : OverField K} [GrpObj G]
    [ModObj G X] (q : X ⟶ Q) (h : ModObj.smul (M := G) (X := X) ≫ q = snd G X ≫ q)
    (U : Q.left.Opens) (r : Γ(X.left, q.left ⁻¹ᵁ U)) : Prop :=
  let a := (ModObj.smul (M := G) (X := X)).left
  let p := (snd G X).left
  let V := q.left ⁻¹ᵁ U
  a.app V r = p.appLE V (a ⁻¹ᵁ V) (by
    have hw : a ≫ q.left = p ≫ q.left := congrArg (fun m => m.left) h
    intro z hz
    change q.left (p z) ∈ U
    change q.left (a z) ∈ U at hz
    rw [← Scheme.Hom.comp_apply, ← hw, Scheme.Hom.comp_apply]
    exact hz) r

structure IsAllStableQuotient {K : Type u} [Field K] {G X Q : OverField K}
    [GrpObj G] [ModObj G X] (q : X ⟶ Q) : Prop where
  invariant : ModObj.smul (M := G) (X := X) ≫ q = snd G X ≫ q
  affine : IsAffineHom q.left
  surjective : Surjective q.left
  universallyOpen : UniversallyOpen q.left
  orbitFibers : ∀ (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L]
    (x y : extensionSpectrum (K := K) L ⟶ X),
    x ≫ q = y ≫ q ↔ ∃ g : extensionSpectrum (K := K) L ⟶ G, g • x = y
  finiteStabilizers : ∀ (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L]
    (x : extensionSpectrum (K := K) L ⟶ X),
    Set.Finite {g : extensionSpectrum (K := K) L ⟶ G | g • x = x}
  invariantSections : ∀ U : Q.left.Opens, IsAffineOpen U →
    Function.Injective (q.left.app U) ∧
    ∀ r : Γ(X.left, q.left ⁻¹ᵁ U),
      (∃ s : Γ(Q.left, U), q.left.app U s = r) ↔ InvariantOnOpen q invariant U r

theorem main :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
      (G X Y QX QY : OverField K) [GrpObj G] [ModObj G X] [ModObj G Y],
      IsLinearlyReductive G →
      IsQuasiProjectiveVariety X → IsQuasiProjectiveVariety Y →
      IsQuasiProjectiveVariety QX → IsQuasiProjectiveVariety QY →
      ∀ (qX : X ⟶ QX) (qY : Y ⟶ QY),
        IsAllStableQuotient (G := G) qX → IsAllStableQuotient (G := G) qY →
        ∀ (f : X ⟶ Y) (fbar : QX ⟶ QY),
          IsModHom G f → IsFinite f.left → qX ≫ fbar = f ≫ qY → IsFinite fbar.left := by
  sorry

end OMA.S_mo_456499
