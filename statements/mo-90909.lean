import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Basic

/-!
# Basic geometric properties of the Shelah–Stern truncated Hilbert unit ball

Source: https://mathoverflow.net/questions/90909 (question body).
Credit: @yhay81

The question recalls Shelah and Stern's construction of an equivalent norm on a Hilbert space
`H` whose unit ball `B` is obtained by intersecting the Hilbert unit ball `{x | ‖x‖ ≤ 1}`
with the symmetric slabs `{x | |⟪x, a⟫| ≤ 1 - δ}` for a family `S` of unit vectors `a`.

We formalize `truncBall S δ := {x : H | ‖x‖ ≤ 1 ∧ ∀ a ∈ S, |⟪x, a⟫| ≤ 1 - δ}` for a set `S`
of unit vectors in a real inner product space `H` and `0 < δ < 1`, and prove that `truncBall S δ`
is convex, symmetric, closed, and satisfies `closedBall 0 (1 - δ) ⊆ truncBall S δ ⊆ closedBall 0 1`
(so its Minkowski functional defines an equivalent norm on `H`).

Not stated here: first-order definability of the Hilbert unit ball or the gap in Lemma 2.9 of
Shelah–Stern asked about in the question.
-/

namespace OMA.S_mo_90909

/-- The truncated unit ball `{x ∈ H | ‖x‖ ≤ 1 ∧ ∀ a ∈ S, |⟪x, a⟫| ≤ 1 - δ}`. -/
def truncBall {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Set H) (δ : ℝ) : Set H :=
  {x : H | ‖x‖ ≤ 1 ∧ ∀ a ∈ S, |@inner ℝ _ _ x a| ≤ 1 - δ}

/-- For a set `S` of unit vectors in a real inner product space `H` and `0 < δ < 1`,
`truncBall S δ` is convex, symmetric, closed, and sandwiched between `closedBall 0 (1 - δ)`
and `closedBall 0 1`. -/
theorem main :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (S : Set H), (∀ a ∈ S, ‖a‖ = 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        Convex ℝ (truncBall S δ) ∧
        (∀ x ∈ truncBall S δ, -x ∈ truncBall S δ) ∧
        IsClosed (truncBall S δ) ∧
        Metric.closedBall (0 : H) (1 - δ) ⊆ truncBall S δ ∧
        truncBall S δ ⊆ Metric.closedBall (0 : H) 1 := by
  sorry

end OMA.S_mo_90909
