import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Commuting linear flows on a real Banach space
Source: https://mathoverflow.net/questions/331556 (question body)

Let `E` be a real Banach space and `A, B : E →L[ℝ] E` commuting bounded linear
operators (`A * B = B * A`). Define the linear flow
`flow A t x := (NormedSpace.exp (t • A)) x`. Then for all `x : E` and `s, t : ℝ`:
1. `flow A 0 x = x`.
2. `HasDerivAt (fun t : ℝ => flow A t x) (A (flow A t x)) t`.
3. The flows commute: `flow A t (flow B s x) = flow B s (flow A t x)`.

Credit: @yhay81

This formalizes the bounded linear case of the commuting-flows property recalled in
the question body (`[X, Y] = 0 ⇒ F_X^t ∘ F_Y^s = F_Y^s ∘ F_X^t`); it does not address
the question's main problem of commuting flows for non-Lipschitz vector fields.
-/

namespace OMA.S_mo_331556

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (A B : E →L[ℝ] E),
      A * B = B * A →
      (∀ x : E, (NormedSpace.exp ((0 : ℝ) • A)) x = x) ∧
      (∀ (t : ℝ) (x : E),
        HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • A)) x)
          (A ((NormedSpace.exp (t • A)) x)) t) ∧
      (∀ (s t : ℝ) (x : E),
        (NormedSpace.exp (t • A)) ((NormedSpace.exp (s • B)) x) =
          (NormedSpace.exp (s • B)) ((NormedSpace.exp (t • A)) x)) := by
  sorry

end OMA.S_mo_331556
