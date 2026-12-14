import Mathlib

/-!
# A strange planar set and the Continuum Hypothesis

Question by David Feldman: https://mathoverflow.net/questions/293843
Formalization by ANaka.

A triangle is read in the usual nondegenerate sense: its three vertices
are not collinear. The condition below ranges over ordered triples, so
it checks all three interior angles. Fractions are of a full turn, 2*pi.

Each digit must occur infinitely often; no assertion about limiting digit
frequencies or blocks is intended. Decimal digits are extracted using the
terminating expansion when there are two expansions. This choice does not
affect the property, since both expansions of a terminating decimal omit
some digits eventually.

The question asks for existence without assuming CH or Martin's axiom.
-/

namespace OMA.S_mo_293843

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The digit in decimal place n+1 after the decimal point of a nonnegative real. -/
noncomputable def decimalDigit (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(10 : ℝ) ^ (n + 1) * x⌋₊ % 10

/-- Every decimal digit occurs arbitrarily far out in the expansion. -/
def recurrentDigits (x : ℝ) : Prop :=
  ∀ d : Fin 10, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ decimalDigit x n = d.val

theorem main :
    ∃ M : Set Plane,
      (∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M,
        ¬ Collinear ℝ ({a, b, c} : Set Plane) →
          recurrentDigits (EuclideanGeometry.angle a b c / (2 * Real.pi))) ∧
      (∀ p : Plane, p ∈ M ∨ ∃ a ∈ M, ∃ b ∈ M, p = midpoint ℝ a b) := by
  sorry

end OMA.S_mo_293843
