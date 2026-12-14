import Mathlib

/-!
# The proposed integral local-global criterion for binary quadratic equations

Source: https://math.stackexchange.com/questions/1477788/classifying-diophantine-equations

The survey asks whether its analysis has a glaring error. Under "Variables = 2, Degree = 2"
it asserts that an integer solution exists exactly when real solutions and solutions modulo
all positive integers exist. This statement records that assertion for a general quadratic
polynomial with integer coefficients, including linear and constant terms. A nonzero quadratic
coefficient ensures genuine degree two. It is an integral assertion, not the rational
Hasse-Minkowski theorem.

The asserted integral criterion is false. The accompanying proof formalizes the classical
negative-Pell counterexample from David Loeffler, Algebraic Number Theory, §5.4,
remark on printed page 50 (PDF page 51):
https://warwick.ac.uk/fac/sci/maths/people/staff/mascot/ma3a6/loeffler.pdf
This is a formalization of a known counterexample, not a claim of a new mathematical discovery.
-/

namespace OMA.S_mse_1477788

/-- Evaluation of a binary quadratic polynomial with integral coefficients in any commutative ring. -/
def quadratic {R : Type*} [CommRing R] (a b c d e f : ℤ) (x y : R) : R :=
  (a : R) * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f

/-- The integral local-global assertion in the survey; a counterexample refutes this assertion. -/
theorem main : ∀ a b c d e f : ℤ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    ((∃ x y : ℤ, quadratic a b c d e f x y = 0) ↔
      (∃ x y : ℝ, quadratic a b c d e f x y = 0) ∧
      ∀ m : ℕ, 0 < m → ∃ x y : ZMod m, quadratic a b c d e f x y = 0) := by
  sorry

end OMA.S_mse_1477788
