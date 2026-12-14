import Mathlib

/-!
# Shafarevich conjecture for Abelian varieties over global function fields

Source: https://mathoverflow.net/questions/466015
Asked by: TCiur
Credit: @evnsnclr

For each fixed dimension, are there only finitely many abelian varieties up to
isomorphism over a global function field with good reduction outside a given
finite set of places?

The first question asks for finiteness of abelian varieties over K. This means
finiteness up to K-isomorphism as group schemes, without a choice of polarization.
Elkies's comment explicitly calls for fixing the dimension:
https://mathoverflow.net/questions/466015#comment1208972_466015

In the opening sentence, a global function field means a finite extension of a
rational function field over a finite field. A place is represented by its
discrete valuation ring inside K, so equivalent valuations define a single
place. Good reduction at a place means extension to an abelian scheme over its
valuation ring, with the prescribed generic fiber up to group scheme isomorphism.

For a numerical check on the characteristic-two examples suggested by Elkies,
take y² + y = x³ + t^m x with m = 1 or 3. Set t to α and α + 1 in the field
of eight elements, where α³ + α + 1 = 0. The discriminant was 1 in each
specialization. Counting affine solutions and the point at infinity gave
9 and 13 points for m = 1, and 13 and 9 points for m = 3, respectively.

Not stated here: The follow-up that excludes isotrivial families is a separate
finiteness question.
-/

namespace OMA.S_mo_466015

open AlgebraicGeometry CategoryTheory

universe u

/-- Places represented by their valuation rings in the function field. -/
abbrev Place (K : Type u) [Field K] :=
  { V : ValuationSubring K // IsDiscreteValuationRing (↥V) }

/-- An abelian scheme is a smooth proper commutative group scheme with
geometrically connected fibers. -/
def IsAbelianScheme {B : Scheme.{u}} (A : CommGrp (Over B)) : Prop :=
  Smooth A.X.hom ∧ IsProper A.X.hom ∧ GeometricallyConnected A.X.hom

/-- An abelian variety has good reduction at a place if it is the generic
fiber of an abelian scheme over the valuation ring. -/
def HasGoodReduction {K : Type u} [Field K] (A : CommGrp (Over (Spec (.of K))))
    (v : Place K) : Prop :=
  ∃ B : CommGrp (Over (Spec (.of (↥v.val)))),
    IsAbelianScheme B ∧ Nonempty
      (((Over.pullback (Spec.map (CommRingCat.ofHom v.val.subtype))).mapCommGrp).obj B ≅ A)

/-- The abelian varieties of dimension g with good reduction outside S. -/
abbrev Varieties {K : Type u} [Field K] (g : ℕ) (S : Finset (Place K)) :=
  { A : CommGrp (Over (Spec (.of K))) //
    IsAbelianScheme A ∧ topologicalKrullDim A.X.left = (g : WithBot ℕ∞) ∧
      ∀ v : Place K, v ∉ S → HasGoodReduction A v }

theorem main :
    ∀ (F K : Type u) [Field F] [Finite F] [Field K] [Algebra (RatFunc F) K]
      [FunctionField F K] (g : ℕ) (S : Finset (Place K)),
      ∃ (n : ℕ) (representatives : Fin n → Varieties g S),
        ∀ A : Varieties g S, ∃ i : Fin n, Nonempty ((representatives i).val ≅ A.val) := by
  sorry

end OMA.S_mo_466015
