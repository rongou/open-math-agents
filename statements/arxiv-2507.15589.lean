import Mathlib

/-!
# A fraction bound for sums of {0,1}-valued random variables

Source: https://arxiv.org/abs/2507.15589, the Lemma labelled `le:binary_rv_fraction` (Valeria
Ambrosio, Jason Miller and Yizheng Yuan, "Tightness of approximations to metrics on non-simple
conformal loop ensemble gaskets").

Let `X₁, …, X_N` be random variables taking values in `{0, 1}`, and suppose that
`P[Xᵢ = 1] ≥ p` for each `i`. Then `P[∑ᵢ Xᵢ ≥ r N] ≥ p - r`.

Conventions: a probability space `(Ω, μ)`; `X : Fin N → Ω → ℝ` with each `X i` measurable and
taking only the values `0` and `1`; probabilities are `μ.real`. We assume `N ≥ 1` and `r ≥ 0`,
which the lemma leaves implicit: for `N = 0` the hypothesis says nothing about `p` (take
`p = 2, r = 0`), and for `r < 0` the bound can exceed `1` (take `p = 1, r = -1`).

Credit: @yhay81

Not stated: the paper's results on metrics on conformal loop ensemble gaskets.
-/

namespace OMA.S_arxiv_2507_15589

open MeasureTheory

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ) (X : Fin N → Ω → ℝ) (p r : ℝ), 1 ≤ N → 0 ≤ r →
    (∀ i, Measurable (X i)) → (∀ i w, X i w = 0 ∨ X i w = 1) →
    (∀ i, p ≤ μ.real {w | X i w = 1}) →
    p - r ≤ μ.real {w | r * N ≤ ∑ i, X i w} := by
  sorry

end OMA.S_arxiv_2507_15589
