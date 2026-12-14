import Mathlib

namespace OMA.S_mo_129993

open WeierstrassCurve

/-- A geometric place, specified by its discrete valuation ring inside K. -/
abbrev Place (k K : Type*) [Field k] [Field K] [Algebra k K] :=
  {R : ValuationSubring K // IsDiscreteValuationRing R ∧ ∀ c : k, algebraMap k K c ∈ R}

/-- A local Weierstrass model with unit discriminant and generic fibre isomorphic to E. -/
def GoodAt {K : Type*} [Field K] (E : WeierstrassCurve K) (R : ValuationSubring K) : Prop :=
  ∃ (W : WeierstrassCurve R) (C : VariableChange K), IsUnit W.Δ ∧ C • E = W.map R.subtype

/-- Adam Harris, https://mathoverflow.net/questions/129993.

For a fixed finite set of places of a curve function field over an algebraically closed
field of characteristic zero, only finitely many K-isomorphism classes of elliptic curves
have nonconstant j-invariant and good reduction outside that set.

Harris asks whether the result holds for the function field of an algebraic curve. We express this as
a finite extension of k(t), with the given embedding of k into K agreeing with the one
through k(t). Its non-constant j-invariant condition means that j lies outside the image
of k. The finite set of places in the first sentence consists here of closed points of the
smooth projective model, equivalently discrete valuation rings of K containing k, including
places above infinity. Good reduction outside S means that at each such place outside S
there exists a local integral equation with unit discriminant. The isomorphism classes
of elliptic curves over K in the opening paragraph are the orbits of nonsingular Weierstrass equations under
admissible changes of variables defined over K.

As a control, for the Legendre equation y² = x(x−1)(x−t) we compared the discriminant
computed from its coefficients with 16t²(t−1)² at t = 0, 1, 2, 3, obtaining 0, 0, 64,
576. At 2 and 3 the computed j-values were 1728 and 21952/9, respectively, agreeing
with 256(1−t+t²)³/(t²(t−1)²) and witnessing nonconstancy. -/
theorem main :
    ∀ (k K : Type*) [Field k] [IsAlgClosed k] [CharZero k] [Field K]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] (S : Finset (Place k K)),
    ((Quotient.mk (MulAction.orbitRel (VariableChange K) (WeierstrassCurve K))) ''
      {E : WeierstrassCurve K | ∃ h : E.IsElliptic,
        @WeierstrassCurve.j K _ E h ∉ Set.range (algebraMap k K) ∧
        ∀ v : Place k K, v ∉ S → GoodAt E v.val}).Finite := by
  sorry

end OMA.S_mo_129993
