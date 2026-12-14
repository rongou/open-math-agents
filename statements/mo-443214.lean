import Mathlib.Data.NNReal.Basic

/-! # Basic properties of real-valued non-Archimedean valuations on a ring
Source: https://mathoverflow.net/questions/443214 (question body)

Let `A` be a ring and `ν : A → NNReal` a non-Archimedean valuation satisfying
`ν 0 = 0`, `ν 1 = 1`, `ν (a * b) = ν a * ν b`, and `ν (a + b) ≤ max (ν a) (ν b)`.
Then:
1. `ν` satisfies the triangle inequality `ν (a + b) ≤ ν a + ν b` (hence is a ring seminorm).
2. `ν (-a) = ν a` for all `a : A`.
3. Ultrametric isosceles principle: if `ν a ≠ ν b`, then `ν (a + b) = max (ν a) (ν b)`.

Credit: @yhay81

This formalizes basic properties of the classical ring valuations and seminorms recalled
in the question body; it does not address the question's main problem of defining
valuations and seminorms on ring spectra.
-/

namespace OMA.S_mo_443214

theorem main :
    ∀ (A : Type) [Ring A] (ν : A → NNReal),
      ν 0 = 0 →
      ν 1 = 1 →
      (∀ a b : A, ν (a * b) = ν a * ν b) →
      (∀ a b : A, ν (a + b) ≤ max (ν a) (ν b)) →
      (∀ a b : A, ν (a + b) ≤ ν a + ν b) ∧
      (∀ a : A, ν (-a) = ν a) ∧
      (∀ a b : A, ν a ≠ ν b → ν (a + b) = max (ν a) (ν b)) := by
  sorry

end OMA.S_mo_443214
