import Mathlib

/-! # Formula for difference between curvature operators?
https://mathoverflow.net/questions/325948 -/
namespace OMA.S_mo_325948

/-- Curvature acting on the third vector field. -/
def curvature {V : Type} [AddCommGroup V] (D : V →+ V →+ V) (br : V → V → V) (x y z : V) : V :=
  D x (D y z) - D y (D x z) - D (br x y) z

/-- The covariant derivative of a vector bundle endomorphism. -/
def endDeriv {V : Type} [AddCommGroup V] (D : V →+ V →+ V) (C : V →+ V) (x y : V) : V :=
  D x (C y) - C (D x y)

/-- A formula on the additive groups of functions and vector fields (also valid
locally). `δ` acts by directional differentiation, `br` is the vector-field
bracket, `D` and `E` are the two Levi-Civita connections. The identities only
need torsion freeness and metric compatibility. Pairing with the respective
metric expresses the curvature operators on decomposable bivectors. -/
theorem main :
    ∀ {S V : Type} [CommRing S] [AddCommGroup V]
      (g : V →+ V →+ S) (C : V →+ V)
      (δ : V → S → S) (br : V → V → V) (D E : V →+ V →+ V),
      (∀ x y, g x y = g y x) →
      (∀ x y, g (C x) y = g x (C y)) →
      (∀ x y, D x y - D y x = br x y) →
      (∀ x y, E x y - E y x = br x y) →
      (∀ x y z, δ x (g y z) = g (D x y) z + g y (D x z)) →
      (∀ x y z, δ x (g y (C z)) = g (E x y) (C z) + g y (C (E x z))) →
      let A := E - D
      (∀ x y z, 2 * g (C (A x y)) z =
        g (endDeriv D C x y) z + g (endDeriv D C y x) z - g (endDeriv D C z x) y) ∧
      (∀ x y z w, g (curvature E br x y z) (C w) - g (curvature D br x y z) w =
        g (curvature D br x y z) (C w - w) +
        g (D x (A y z) - A y (D x z) - A (D x y) z -
          (D y (A x z) - A x (D y z) - A (D y x) z) +
          (A x (A y z) - A y (A x z))) (C w)) := by sorry

end OMA.S_mo_325948
