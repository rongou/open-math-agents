import Mathlib

namespace OMA.S_mo_418911

abbrev GeometricResidueField (p : ℕ) [Fact (Nat.Prime p)] :=
  AlgebraicClosure (IsLocalRing.ResidueField (PadicComplexInt p))

noncomputable def geometricReduction (p : ℕ) [Fact (Nat.Prime p)]
    (W : WeierstrassCurve (PadicComplexInt p)) :
    WeierstrassCurve (GeometricResidueField p) :=
  W.map ((algebraMap (IsLocalRing.ResidueField (PadicComplexInt p))
    (GeometricResidueField p)).comp (IsLocalRing.residue (PadicComplexInt p)))

open scoped Classical in
def HasSupersingularReduction (p : ℕ) [Fact (Nat.Prime p)]
    (W : WeierstrassCurve (PadicComplexInt p)) : Prop :=
  let E := (geometricReduction p W).toAffine
  (∀ x y, E.Equation x y → E.Nonsingular x y) ∧
    (∀ P : E.Point, p • P = 0 → P = 0)

/--
Cláudio da Silva Velasque asked this question at
https://mathoverflow.net/questions/418911.

The first bullet asks whether the modular discriminant has p-adic valuation zero
at every point of supersingular reduction on X₀(1), for p = 2, 3, 5, 7, or 13.

The words *point of supersingular reduction* are read in the p-adic moduli
sense. Over ℂₚ, such a point is represented by an integral Weierstrass model
whose geometric special fiber is smooth and has trivial geometric p-torsion.
The point at infinity of a Weierstrass cubic is always smooth, so the test
for smoothness uses the affine chart. The first bullet's valuation of Δ is
taken with the integral Hodge lattice supplied by that good model. In the
basis given by the model's invariant differential, the value of the modular
discriminant is W.Δ. Changing the integral basis multiplies that value by a
unit. Additive valuation zero is expressed as multiplicative valuation one.
This is the good-reduction convention used in Appendix A of
https://arxiv.org/abs/math/0701168.

At p = 2, 3, 5, 7, and 13, respectively, I enumerated the prime-field
solutions of the affine equation and tested both partial derivatives for
the models y² + y = x³, y² = x³ − x, y² = x³ + 1, y² = x³ + x, and
y² = x³ + x + 4. Including infinity, each had p + 1 points, so its
Frobenius trace was zero. The computed discriminants were −27, 64, −432,
−64, and −6976, respectively, each prime to its p.

Not stated here: The ordinary valuation bound concerns a different locus.
The definition of the forgetful functor and the isomorphism concern the
map from X₀(p) to X₀(1).
-/
theorem main :
    ∀ (p : ℕ) [Fact (Nat.Prime p)],
      (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13) →
      ∀ W : WeierstrassCurve (PadicComplexInt p),
        HasSupersingularReduction p W →
          (PadicComplex.valued p).v ((PadicComplexInt p).subtype W.Δ) = 1 := by
  sorry

end OMA.S_mo_418911
