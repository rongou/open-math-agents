import Mathlib

/-!
# A sequence lemma: a recursion r_t ≤ g δ_t − δ_{t+1} + N bounds the smallest r_t

Source: https://arxiv.org/abs/2503.02225, Lemma A.8 (Dimitris Oikonomou and Nicolas Loizou,
"Sharpness-Aware Minimization: General Analysis and Improved Rates")

Let (r_t) and (δ_t), t ≥ 0, be sequences of non-negative real numbers, and let g > 1 and N ≥ 0 be
reals. If r_t ≤ g δ_t − δ_{t+1} + N, then for every T ≥ 1 the minimum of r_t over 0 ≤ t ≤ T − 1 is
at most (g^T / T) δ_0 + N.

Modelling notes. The sequences are functions ℕ → ℝ. The minimum over 0 ≤ t ≤ T − 1 is the
`Finset.inf'` of r over `Finset.range T`, which is nonempty because T ≥ 1 (the paper leaves the
horizon T ≥ 1 implicit; it is needed for the minimum and the division by T to make sense). The
recursion is only assumed for the indices t < T, which are the only ones the paper's argument uses;
this hypothesis is implied by the recursion holding for all t. This is an auxiliary lemma from the
paper's appendix, used in its convergence analysis; it is a result proved in the paper, not an open
question.
-/

namespace OMA.S_arxiv_2503_02225

theorem main : ∀ (r δ : ℕ → ℝ) (g N : ℝ) (T : ℕ) (hT : 0 < T),
    (∀ t, 0 ≤ r t) → (∀ t, 0 ≤ δ t) → 1 < g → 0 ≤ N →
    (∀ t < T, r t ≤ g * δ t - δ (t + 1) + N) →
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr hT.ne') r ≤ g ^ T / T * δ 0 + N := by
  sorry

end OMA.S_arxiv_2503_02225
