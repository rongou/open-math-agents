import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Hilbert-space norm on a spin factor (Cartan factor of type IV)
Source: https://mathoverflow.net/questions/451266 (question body)

Let `A` be a nontrivial complex C*-algebra (`NormedRing A`, `NormedAlgebra ℂ A`,
`StarRing A`, `StarModule ℂ A`, `CStarRing A`, `Nontrivial A`), and let `V` be a real
subspace of self-adjoint elements of `A` (`∀ a ∈ V, star a = a`) with a function
`B : A → A → ℝ` such that `∀ a ∈ V, ∀ b ∈ V, a * b + b * a = (2 * B a b : ℂ) • (1 : A)`.
Then for all `a, b ∈ V`:
1. `a * a = (B a a : ℂ) • (1 : A)`.
2. `0 ≤ B a a` and `‖a‖ ^ 2 = B a a` (so `‖a‖ = Real.sqrt (B a a)` and `B a a = 0 ↔ a = 0`).
3. The parallelogram law holds on `V`:
   `‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2`.

Credit: @yhay81

This formalizes the Hilbert-space norm structure of the self-adjoint Cartan factor of
type IV (`ab* + b*a ∈ ℂ1`) recalled in the question body; it does not address the
question's main problem on the operator-space injective envelope of UHF / CAR algebras.
-/

namespace OMA.S_mo_451266

theorem main :
    ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [StarModule ℂ A]
      [CStarRing A] [Nontrivial A]
      (V : Submodule ℝ A) (B : A → A → ℝ),
      (∀ a ∈ V, star a = a) →
      (∀ a ∈ V, ∀ b ∈ V, a * b + b * a = ((2 * B a b : ℝ) : ℂ) • (1 : A)) →
      (∀ a ∈ V, a * a = ((B a a : ℝ) : ℂ) • (1 : A)) ∧
      (∀ a ∈ V, 0 ≤ B a a ∧ ‖a‖ ^ 2 = B a a ∧ (B a a = 0 ↔ a = 0)) ∧
      (∀ a ∈ V, ∀ b ∈ V, ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) := by
  sorry

end OMA.S_mo_451266
