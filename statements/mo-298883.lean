import Mathlib.Algebra.Polynomial.Derivative

/-!
# Algebraic Fourier transform and Weyl commutation relations for D-modules

Source: https://mathoverflow.net/questions/298883 (question body).

The question recalls the Fourier transform of a D-module on `ℂⁿ`, which keeps the underlying
module and twists the Weyl algebra action by `x_i ↦ -∂_i`, `∂_i ↦ x_i`. Here we formalize the
underlying one-variable Weyl algebra identities:
1. In any ring `A`, if `x, d : A` satisfy `d * x - x * d = 1`, then `d * x ^ (n + 1) - x ^ (n + 1) * d = (n + 1 : ℕ) * x ^ n`
   for all `n : ℕ`.
2. The Fourier swap `fourierSwap (x, d) = (-d, x)` preserves the Weyl commutation relation
   `d' * x' - x' * d' = 1` and satisfies `fourierSwap^[4] (x, d) = (x, d)`.
3. On `Polynomial R` (for any commutative ring `R`), `mulX` (multiplication by `X`) and
   `Polynomial.derivative` realize the Weyl relation `derivative ∘ₗ mulX - mulX ∘ₗ derivative = 1`
   in `Module.End R (Polynomial R)`.

Credit: @yhay81

Not stated here: multivariable Weyl algebras, Fourier transform of D-modules on `ℂⁿ`, compact
Lie groups, flag varieties, and the open question on a Lie-group Fourier transform for D-modules.
-/

namespace OMA.S_mo_298883

/-- The algebraic Fourier swap `(x, d) ↦ (-d, x)` on pairs of elements in a ring. -/
def fourierSwap {A : Type*} [Ring A] (p : A × A) : A × A :=
  (-p.2, p.1)

/-- Multiplication by `X` as an `R`-linear endomorphism of `Polynomial R`. -/
noncomputable def mulX {R : Type*} [CommRing R] : Module.End R (Polynomial R) :=
  LinearMap.mulLeft R Polynomial.X

/-- Weyl commutation identities, preservation and order-4 periodicity under the algebraic Fourier
swap, and realization by `(mulX, Polynomial.derivative)` on `Polynomial R`. -/
theorem main :
    (∀ {A : Type*} [Ring A] (x d : A), d * x - x * d = 1 →
      (∀ n : ℕ, d * x ^ (n + 1) - x ^ (n + 1) * d = ((n + 1 : ℕ) : A) * x ^ n) ∧
      ((fourierSwap (x, d)).2 * (fourierSwap (x, d)).1 -
        (fourierSwap (x, d)).1 * (fourierSwap (x, d)).2 = 1) ∧
      fourierSwap^[4] (x, d) = (x, d)) ∧
    (∀ {R : Type*} [CommRing R],
      Polynomial.derivative ∘ₗ (mulX (R := R)) - (mulX (R := R)) ∘ₗ Polynomial.derivative = 1) := by
  sorry

end OMA.S_mo_298883
