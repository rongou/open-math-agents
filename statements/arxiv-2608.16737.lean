import Mathlib

/-!
# The Maclaurin bound behind `e_k ≤ C(h, k) (e₁/h)^k`

Source: https://arxiv.org/abs/2608.16737, the Lemma labelled `lemma:bound on e_k` (Georg
Oberdieck, "Gromov-Witten theory of abelian varieties in families and modular forms").

The lemma: for an effective class `v` on an abelian variety of dimension `h`, writing
`χ_v(t) = t^h - e₁ t^{h-1} + ⋯ + (-1)^h e_h`, one has `e_k ≤ C(h, k) (e₁/h)^k`. The paper's
proof: `e_k = e_k(b₁, …, b_h)` is the elementary symmetric polynomial in the roots of `χ_v`,
which are real and nonnegative, and the result follows from the Maclaurin inequality
`e_k(b)/C(h, k) ≤ (e₁(b)/h)^k`. We state this algebraic core: for real `b₁, …, b_h ≥ 0` and
every `k`, `e_k(b) ≤ C(h, k) ((b₁ + ⋯ + b_h)/h)^k`.

Conventions: `b : Fin h → ℝ`; `e_k(b)` is the sum over the `k`-element subsets `T` of
`∏_{i ∈ T} bᵢ`.

Credit: @yhay81

Not stated: that the roots of `χ_v` are real and nonnegative (a fact about abelian varieties
the paper cites), the other Maclaurin inequalities, and the paper's Gromov-Witten results.
-/

namespace OMA.S_arxiv_2608_16737

theorem main : ∀ (h : ℕ) (b : Fin h → ℝ), (∀ i, 0 ≤ b i) → ∀ k : ℕ,
    ∑ T ∈ Finset.univ.powersetCard k, ∏ i ∈ T, b i ≤ (h.choose k : ℝ) * ((∑ i, b i) / h) ^ k := by
  sorry

end OMA.S_arxiv_2608_16737
