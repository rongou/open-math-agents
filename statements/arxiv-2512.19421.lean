import Mathlib

/-!
# Two-sided bounds for differences of powers

Source: https://arxiv.org/abs/2512.19421, Lemma (label `alg_lem`) (Karthik Adimurthi and Mitesh
Modasiya, "Hölder regularity of doubly nonlinear nonlocal quasilinear parabolic equations in
some mixed singular - degenerate regime")

Let `c₁, c₂ ∈ (0, ∞)` and `c₁ ≤ α, β ≤ c₂` with `α ≥ β`. Then for any `1 ≤ q < ∞`,
`q (c₁^q / c₂) (α - β) ≤ α^q - β^q ≤ q (c₂^q / c₁) (α - β)`, and for `0 < q < 1`,
`q (c₁ / c₂^{2-q}) (α - β) ≤ α^q - β^q ≤ q (c₂ / c₁^{2-q}) (α - β)`.

Conventions: all numbers are real and the powers are `Real.rpow`.

Credit: @yhay81

Not stated: the paper's Hölder regularity results.
-/

namespace OMA.S_arxiv_2512_19421

theorem main : ∀ c₁ c₂ α β q : ℝ, 0 < c₁ → c₁ ≤ β → β ≤ α → α ≤ c₂ →
    (1 ≤ q → q * (c₁ ^ q / c₂) * (α - β) ≤ α ^ q - β ^ q ∧
      α ^ q - β ^ q ≤ q * (c₂ ^ q / c₁) * (α - β)) ∧
    (0 < q → q < 1 → q * (c₁ / c₂ ^ (2 - q)) * (α - β) ≤ α ^ q - β ^ q ∧
      α ^ q - β ^ q ≤ q * (c₂ / c₁ ^ (2 - q)) * (α - β)) := by
  sorry

end OMA.S_arxiv_2512_19421
