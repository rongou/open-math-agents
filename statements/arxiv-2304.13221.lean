import Mathlib

/-!
# Compactness of the bounded-scale mollification family

Samuel Lanthaler, Zongyi Li, and Andrew M. Stuart,
*Nonlocality and Nonlinearity Implies Universality in Operator Learning*,
Lemma A.4, equation (A.1).
https://arxiv.org/abs/2304.13221

The adapted operators on the paper's normed space of continuously
differentiable functions have the identity at scale zero, a uniform operator
norm bound, and continuous dependence on scale for a fixed input by Lemma A.2.
The statement uses those properties of the family directly. The images of a
compact input set over all scales from zero to a fixed positive scale form a
compact set in the same norm.
-/

namespace OMA.S_arxiv_2304_13221

open Set

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℝ → E →L[ℝ] E), M 0 = ContinuousLinearMap.id ℝ E →
    (∃ C : ℝ, ∀ t ∈ Ici (0 : ℝ), ‖M t‖ ≤ C) →
    (∀ u : E, ContinuousOn (fun t => M t u) (Ici (0 : ℝ))) →
    ∀ (K : Set E), IsCompact K → ∀ (δ : ℝ), 0 < δ →
    IsCompact (⋃ t ∈ Icc 0 δ, M t '' K) := by
  sorry

end OMA.S_arxiv_2304_13221
