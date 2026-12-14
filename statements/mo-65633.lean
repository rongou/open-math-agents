import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Real.Basic

/-!
# Cauchy-Schwarz inequality and variance identity in an algebraic probability space

Source: https://mathoverflow.net/questions/65633 (question body).

The question discusses formalizing probability in terms of an algebra `A` of random variables
equipped with an expectation functional `E : A → ℝ` subject to standard axioms. We formalize two
fundamental consequences for any commutative `ℝ`-algebra `A` with a unital positive linear
functional `E : A →ₗ[ℝ] ℝ` (`E 1 = 1` and `∀ X, 0 ≤ E (X * X)`):
1. Cauchy-Schwarz inequality: `(E (X * Y)) ^ 2 ≤ E (X * X) * E (Y * Y)`.
2. Variance identity and nonnegativity:
   `E ((X - E X • 1) * (X - E X • 1)) = E (X * X) - (E X) ^ 2` and `0 ≤ E (X * X) - (E X) ^ 2`.

Conventions: `A` is a commutative `ℝ`-algebra (`[CommRing A] [Algebra ℝ A]`), and `E : A →ₗ[ℝ] ℝ`
is an `ℝ`-linear map.

Credit: @yhay81

Not stated here: conjugation-invariant functions on `U(n)`, Haar integrals, arithmetic function
algebras `B(a, b, c)`, and limiting isomorphisms `A(∞) ≅ B(∞)`.
-/

namespace OMA.S_mo_65633

theorem main :
    ∀ (A : Type) [CommRing A] [Algebra ℝ A] (E : A →ₗ[ℝ] ℝ),
      E 1 = 1 →
      (∀ X : A, 0 ≤ E (X * X)) →
      (∀ X Y : A, (E (X * Y)) ^ 2 ≤ E (X * X) * E (Y * Y)) ∧
      (∀ X : A,
        E ((X - E X • (1 : A)) * (X - E X • (1 : A))) = E (X * X) - (E X) ^ 2 ∧
        0 ≤ E (X * X) - (E X) ^ 2) := by
  sorry

end OMA.S_mo_65633
