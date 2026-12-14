import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Nat.Choose.Sum

/-! # Power-bounded elements of a non-Archimedean normed commutative ring form a subring
Source: https://mathoverflow.net/questions/401958 (question body)

Let `A` be a normed commutative ring (`NormedCommRing A`) satisfying the ultrametric
inequality `∀ a b : A, ‖a + b‖ ≤ max ‖a‖ ‖b‖`. Then the set of power-bounded elements
`A° := {x : A | ∃ C : ℝ, ∀ n : ℕ, ‖x ^ n‖ ≤ C}` is the underlying set of a subring
of `A`.

Credit: @yhay81

This formalizes the foundational fact from the question body that the power-bounded
elements `A°` of a non-Archimedean normed commutative ring (such as an affinoid
algebra) form a subring; it does not address the question's main problem of giving
a general algorithm to compute `A°` for an affinoid `K`-algebra.
-/

namespace OMA.S_mo_401958

theorem main :
    ∀ (A : Type) [NormedCommRing A],
      (∀ a b : A, ‖a + b‖ ≤ max ‖a‖ ‖b‖) →
      ∃ S : Subring A,
        (S : Set A) = {x : A | ∃ C : ℝ, ∀ n : ℕ, ‖x ^ n‖ ≤ C} := by
  sorry

end OMA.S_mo_401958
