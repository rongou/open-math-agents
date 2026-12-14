import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic

/-!
# Lie algebra of Hamiltonian `(1,0)` vector fields on 4-manifold

Source: https://mathoverflow.net/questions/483516
Credit: @yhay81

On a complex surface (`4`-manifold with integrable `SU(2)` structure) equipped with a
holomorphic symplectic `2`-form `Ω = dz_1 ∧ dz_2`, the question considers the `(1,0)`
vector fields `X_φ^μ = Ω^{μν} ∂_ν φ` and asks what this Lie algebra is. In a follow-up
comment, the author claims that these vector fields span all `(1,0)` vector fields.

We formalize the Darboux-coordinate algebra of polynomial functions `MvPolynomial (Fin 2) ℂ`
with partial derivatives `∂_0 = pderiv 0`, `∂_1 = pderiv 1`, complex Poisson bracket
`{f, g} = ∂_0 f * ∂_1 g - ∂_1 f * ∂_0 g`, and Hamiltonian `(1,0)` vector fields
`X_f = (∂_1 f, -∂_0 f)`, proving:
1. `{·, ·}` is skew-symmetric, satisfies the Leibniz rule, and satisfies the Jacobi identity
   (forming a Poisson algebra).
2. `f ↦ X_f` is a Lie algebra anti-homomorphism: `[X_f, X_g] = -X_{f,g}` (so the image is
   a Lie subalgebra of `(1,0)` vector fields).
3. Every Hamiltonian `(1,0)` vector field `X_f` is holomorphically divergence-free:
   `div_{(1,0)}(X_f) = ∂_0 X_f^0 + ∂_1 X_f^1 = 0`.
4. Consequently, Hamiltonian `(1,0)` vector fields form a **proper** Lie subalgebra of all
   `(1,0)` vector fields (refuting the comment's claim that they span all `(1,0)` vector
   fields): e.g. `Y = (z_0, 0)` has `div_{(1,0)}(Y) = 1 ≠ 0` and is not of the form `X_f`
   for any `f`.
-/

namespace OMA.S_mo_483516

open MvPolynomial

/-- The complex Darboux Poisson bracket `{f, g} = ∂_0 f * ∂_1 g - ∂_1 f * ∂_0 g` on `ℂ[z_0, z_1]`. -/
noncomputable def poissonBracket (f g : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  pderiv (0 : Fin 2) f * pderiv (1 : Fin 2) g - pderiv (1 : Fin 2) f * pderiv (0 : Fin 2) g

/-- The Hamiltonian `(1,0)` vector field `X_f = (∂_1 f, -∂_0 f)` associated to `f`. -/
noncomputable def hamField (f : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ :=
  (pderiv (1 : Fin 2) f, -pderiv (0 : Fin 2) f)

/-- The Lie bracket `[X, Y]` of two `(1,0)` polynomial vector fields on `ℂ^2`. -/
noncomputable def lieBracket (X Y : MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ :=
  (X.1 * pderiv (0 : Fin 2) Y.1 + X.2 * pderiv (1 : Fin 2) Y.1 -
      (Y.1 * pderiv (0 : Fin 2) X.1 + Y.2 * pderiv (1 : Fin 2) X.1),
    X.1 * pderiv (0 : Fin 2) Y.2 + X.2 * pderiv (1 : Fin 2) Y.2 -
      (Y.1 * pderiv (0 : Fin 2) X.2 + Y.2 * pderiv (1 : Fin 2) X.2))

/-- The `(1,0)` holomorphic divergence `∂_0 X^0 + ∂_1 X^1` of a `(1,0)` vector field. -/
noncomputable def holoDiv (X : MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  pderiv (0 : Fin 2) X.1 + pderiv (1 : Fin 2) X.2

theorem main :
    (∀ f g : MvPolynomial (Fin 2) ℂ,
      poissonBracket f g = -poissonBracket g f) ∧
    (∀ f g h : MvPolynomial (Fin 2) ℂ,
      poissonBracket f (g * h) = poissonBracket f g * h + g * poissonBracket f h) ∧
    (∀ f g h : MvPolynomial (Fin 2) ℂ,
      poissonBracket f (poissonBracket g h) +
        poissonBracket g (poissonBracket h f) +
        poissonBracket h (poissonBracket f g) = 0) ∧
    (∀ f g : MvPolynomial (Fin 2) ℂ,
      lieBracket (hamField f) (hamField g) =
        (-(hamField (poissonBracket f g)).1, -(hamField (poissonBracket f g)).2)) ∧
    (∀ f : MvPolynomial (Fin 2) ℂ, holoDiv (hamField f) = 0) ∧
    (∃ Y : MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ,
      holoDiv Y ≠ 0 ∧ ∀ f : MvPolynomial (Fin 2) ℂ, hamField f ≠ Y) := by
  sorry

end OMA.S_mo_483516
