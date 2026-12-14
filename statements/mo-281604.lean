import Mathlib

/-!
# Existence of birational sections over a center of an exceptional divisor

MathOverflow question 281604 by Li Yutong.
https://mathoverflow.net/questions/281604

Given a terminal variety X and a fixed exceptional prime divisor E over X with
normal center W, does a resolution extracting E contain a subvariety of that
divisor mapping birationally onto W?

The phrase mild singularities (say terminal singularities) selects terminal
singularities in the usual characteristic-zero setting. The question leaves
the ground field unspecified, and the cone comment considers a ground field
that is not algebraically closed. Varieties are integral separated schemes of
finite type over that field.

The phrase exceptional divisor over X uses the standard convention of a prime
divisor represented on a normal birational model, with center of codimension
at least two. The equality f(E) = W is expressed by a surjection to the closed
subvariety W. The sentence Suppose W is normal supplies normality of W.
The minimal log canonical center parenthetical motivates that assumption.
The question asks to extract the divisor E, so the two representatives must
agree on open neighborhoods of their generic points over X. A resolution is
proper and birational with smooth source. A subset mapping birationally to W
can be taken with its reduced closure inside the extracted divisor.

Terminality uses the positive discrepancy test on one resolution. A nonzero
alternating functional identifies the rational top differential line with the
function field. The coefficient c describes a local generator of a positive
Cartier multiple of the canonical divisor. Its coefficient in a generator on
the resolution belongs to the maximal ideal at every exceptional prime.
Schreieder, Birational Geometry, Definitions 14.3 and 14.5 and Remark 14.4.
https://www.iag.uni-hannover.de/fileadmin/iag/homepages/schreieder/BirationalGeometry/Birational-Geometry.pdf#page=63

Not stated here: the follow-up about special cases, which asks for a range
of hypotheses instead of a separate specified implication.

Controls: for the blowup of a rational point on a smooth surface, the
exceptional projective line has a rational point as the subvariety over W.
For the real quadratic cone in four variables, the vertex blowup chart
substitution x = (t, tu, tv, tw) gives a factor of t in the pulled-back
canonical generator, so the discrepancy is positive. At t = 1, 2, 3
and (u, v, w) = (0, 0, i), the residue coefficient computed from the
Jacobian agrees with t / (2w). The exceptional quadric has empty real
locus by the sum-of-squares equation. Projection to that proper quadric
defines a rational map from every resolution, so Lang–Nishimura gives the
obstruction on every resolution. Poonen, Rational Points on Varieties,
Theorem 3.6.11.
https://math.mit.edu/~poonen/papers/Qpoints.pdf#page=106
-/

namespace OMA.S_mo_281604

open AlgebraicGeometry CategoryTheory

universe u

structure Variety (k : Type u) [Field k] where
  carrier : Scheme.{u}
  toSpec : carrier ⟶ Spec (CommRingCat.of k)
  integral : IsIntegral carrier
  finiteType : LocallyOfFiniteType toSpec
  quasiCompact : QuasiCompact toSpec
  separated : IsSeparated toSpec

variable {k : Type u} [Field k]

instance (X : Variety k) : IsIntegral X.carrier := X.integral

def OverBase (X Y : Variety k) (f : X.carrier ⟶ Y.carrier) : Prop :=
  f ≫ Y.toSpec = X.toSpec

def Normal (X : Variety k) : Prop :=
  ∀ x : X.carrier, IsIntegrallyClosed (X.carrier.presheaf.stalk x)

def CodimensionOne {X : Scheme.{u}} (x : X) : Prop :=
  ringKrullDim (X.presheaf.stalk x) = 1

def CodimensionAtLeastTwo {X : Scheme.{u}} (x : X) : Prop :=
  1 < ringKrullDim (X.presheaf.stalk x)

def Birational {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ (U : Scheme.{u}) (_ : Nonempty U) (i : U ⟶ X),
    IsOpenImmersion i ∧ IsOpenImmersion (i ≫ f)

def Resolution (X Y : Variety k) (f : Y.carrier ⟶ X.carrier) : Prop :=
  OverBase Y X f ∧ Birational f ∧ IsProper f ∧ Smooth Y.toSpec

noncomputable abbrev functionFieldAlgebra (X : Variety k) :
    Algebra k X.carrier.functionField :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.toSpec.appTop ≫
    X.carrier.presheaf.germ ⊤ (genericPoint X.carrier) (by simp)).hom.toAlgebra

def CanonicalGenerator {A K : Type u} [CommRing A] [Field K] [Algebra k K]
    (ι : A →+* K) {n : ℕ}
    (ω : AlternatingMap K (KaehlerDifferential k K) K (Fin n)) (b : K) : Prop :=
  b ≠ 0 ∧
  (∃ t : Fin n → A, ω (fun j ↦ KaehlerDifferential.D k K (ι (t j))) = b) ∧
  ∀ t : Fin n → A, ∃ a : A,
    ω (fun j ↦ KaehlerDifferential.D k K (ι (t j))) = ι a * b

def Terminal (X : Variety k) : Prop :=
  letI := functionFieldAlgebra X
  let K := X.carrier.functionField
  let n := Module.finrank K (KaehlerDifferential k K)
  Normal X ∧
  ∃ (Y : Variety k) (r : Y.carrier ⟶ X.carrier)
    (e : Y.carrier.functionField ≃+* K)
    (ω : AlternatingMap K (KaehlerDifferential k K) K (Fin n)) (m : ℕ),
    Resolution X Y r ∧ ω ≠ 0 ∧ 0 < m ∧
    (∀ a : X.carrier.presheaf.stalk (r (genericPoint Y.carrier)),
      e ((r.stalkMap (genericPoint Y.carrier)).hom a) =
        algebraMap _ K a) ∧
    ∀ x : X.carrier, ∃ (U : X.carrier.Opens) (c : K),
      x ∈ U ∧ c ≠ 0 ∧
      (∀ y ∈ U, CodimensionOne y →
        let ι := algebraMap (X.carrier.presheaf.stalk y) K
        ∃ (b : K) (a : X.carrier.presheaf.stalk y),
          CanonicalGenerator (k := k) ι ω b ∧ IsUnit a ∧ c = ι a * b ^ m) ∧
      ∀ z : Y.carrier, r z ∈ U → CodimensionOne z → CodimensionAtLeastTwo (r z) →
        let ι := e.toRingHom.comp
          (algebraMap (Y.carrier.presheaf.stalk z) Y.carrier.functionField)
        ∃ (b : K) (a : Y.carrier.presheaf.stalk z),
          CanonicalGenerator (k := k) ι ω b ∧
          a ∈ IsLocalRing.maximalIdeal (Y.carrier.presheaf.stalk z) ∧ c = ι a * b ^ m

def PrimeDivisor (E Y : Variety k) (i : E.carrier ⟶ Y.carrier) : Prop :=
  OverBase E Y i ∧ IsClosedImmersion i ∧ CodimensionOne (i (genericPoint E.carrier))

def SameDivisor {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X) (y : Y) (z : Z) :
    Prop :=
  ∃ (U : Scheme.{u}) (i : U ⟶ Y) (j : U ⟶ Z) (v : U),
    IsOpenImmersion i ∧ IsOpenImmersion j ∧ i v = y ∧ j v = z ∧ i ≫ f = j ≫ g

theorem main :
    ∀ {k : Type u} [Field k] [CharZero k]
      (X Y W E : Variety k) (f : Y.carrier ⟶ X.carrier)
      (e : E.carrier ⟶ Y.carrier) (i : W.carrier ⟶ X.carrier) (p : E.carrier ⟶ W.carrier),
      Terminal X → Normal Y → Normal W → OverBase Y X f → Birational f →
      PrimeDivisor E Y e → OverBase W X i → IsClosedImmersion i →
      CodimensionAtLeastTwo (i (genericPoint W.carrier)) →
      Function.Surjective p → e ≫ f = p ≫ i →
      ∃ (Z E' T : Variety k) (g : Z.carrier ⟶ X.carrier) (e' : E'.carrier ⟶ Z.carrier)
        (j : T.carrier ⟶ E'.carrier) (s : T.carrier ⟶ W.carrier),
        Resolution X Z g ∧ PrimeDivisor E' Z e' ∧
        SameDivisor f g (e (genericPoint E.carrier)) (e' (genericPoint E'.carrier)) ∧
        OverBase T E' j ∧ IsClosedImmersion j ∧ Birational s ∧ j ≫ e' ≫ g = s ≫ i := by
  sorry

end OMA.S_mo_281604
