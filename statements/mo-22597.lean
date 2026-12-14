import Mathlib

namespace OMA.S_mo_22597

/- A cohomologically graded dg Lie algebra over ℚ concentrated in degrees 0 and 1.
The (1,1) bracket and the differential out of degree 1 vanish by grading.
The (1,0) bracket is minus the (0,1) bracket. -/
structure TwoTermDGLA (A V : Type) [LieRing A] [LieAlgebra ℚ A]
    [AddCommGroup V] [Module ℚ V] where
  act : A →ₗ[ℚ] V →ₗ[ℚ] V
  d : A →ₗ[ℚ] V
  rep : ∀ a b x, act ⁅a, b⁆ x = act a (act b x) - act b (act a x)
  deriv : ∀ a b, d ⁅a, b⁆ = act a (d b) - act b (d a)

/-- The differential of the MC twist in degree zero. Every element of `V`
is Maurer–Cartan since both terms in its MC equation lie in degree two. -/
def twistedD {A V : Type} [LieRing A] [LieAlgebra ℚ A]
    [AddCommGroup V] [Module ℚ V] (g : TwoTermDGLA A V) (p : V) : A →ₗ[ℚ] V :=
  g.d - LinearMap.flip g.act p

/-- Title: Twisting an L-infinity-morphism with "non-associated" Maurer-Cartan elements.
Source: https://mathoverflow.net/questions/22597

Arbitrary choices of source and target MC elements do not permit twisting
with the prescribed translated Taylor coefficients. Already for a strict
identity, all its higher coefficients vanish, and its translated unary
coefficient would still be the identity. The first morphism equation is the
chain-map equation, which fails in the example. In fact even permitting an
arbitrary replacement for the unary term cannot yield a quasi-isomorphism:
degree-zero cohomology of these two-term complexes is just the kernel. -/
theorem main :
    ∃ (A V : Type) (_ : LieRing A) (_ : LieAlgebra ℚ A)
      (_ : AddCommGroup V) (_ : Module ℚ V) (g : TwoTermDGLA A V) (omega : V),
      omega ≠ 0 ∧ twistedD g 0 ≠ twistedD g omega ∧
        IsEmpty ((LinearMap.ker (twistedD g 0)) ≃ₗ[ℚ]
          (LinearMap.ker (twistedD g omega))) := by
  sorry
end OMA.S_mo_22597
