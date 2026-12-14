import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Order.Ring.Int

/-!
# MathOverflow 242701: Construction of model of arithmetic from an arbitrary model

A model of `PA⁻` is equivalently the nonnegative cone `M = {x : R | 0 ≤ x}` of a discretely
linearly ordered commutative ring `R` (satisfying `∀ x : R, 0 < x → 1 ≤ x`), and a non-standard
element `a ∈ M` satisfies `∀ n : ℕ, (n : R) < a`.

This formalization establishes:
1. Every non-standard element `a` of a linearly ordered commutative ring `R` is transcendental over
   `ℤ`: no nonzero integer polynomial vanishes at `a`.
2. For every discretely linearly ordered commutative ring `R`, every non-standard element `a : R`,
   and every exponent `d ≥ 2`, there exists a proper submodel `M' ⊆ {x : R | 0 ≤ x}` (realized as
   the nonnegative cone of `ℤ[a^d]`) satisfying `PA⁻` (closure under `0, 1, +, *` and order
   subtraction) and Robinson arithmetic `Q` (every nonzero element has a predecessor), containing
   all standard naturals and an element `b ∈ M'` with `a < b`, while omitting `a`.
-/

namespace OMA.S_mo_242701

theorem main :
    (∀ {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
      (a : R),
      (∀ n : ℕ, (n : R) < a) →
      ∀ P : Polynomial ℤ,
        Polynomial.eval₂ (Int.castRingHom R) a P = 0 → P = 0) ∧
    (∀ {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
      (hdisc : ∀ x : R, 0 < x → 1 ≤ x)
      (a : R),
      (∀ n : ℕ, (n : R) < a) →
      ∀ d : ℕ, 2 ≤ d →
        ∃ M' : Set R,
          (∀ x ∈ M', 0 ≤ x) ∧
          0 ∈ M' ∧ 1 ∈ M' ∧
          (∀ x ∈ M', ∀ y ∈ M', x + y ∈ M' ∧ x * y ∈ M') ∧
          (∀ x ∈ M', ∀ y ∈ M', x ≤ y → ∃ z ∈ M', x + z = y) ∧
          (∀ x ∈ M', x = 0 ∨ ∃ y ∈ M', y + 1 = x) ∧
          (∀ n : ℕ, (n : R) ∈ M') ∧
          a ∉ M' ∧
          (∃ b ∈ M', a < b)) := by
  sorry

end OMA.S_mo_242701
