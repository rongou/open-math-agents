import Mathlib

/-!
# A bound on differences of 2H-th powers

Source: https://arxiv.org/abs/2404.07013, Lemma (label `lemma: 2H power difference`) (U. Erdoğan,
G. J. Lord and R. B. Schieven, "Numerical approximation of SDEs driven by fractional Brownian
motion for all H ∈ (0,1) using WIS integration")

Let `t, s ∈ [0, T]`. Then `|t^{2H} - s^{2H}| ≤ |t - s|^{2H}` if `H ≤ 1/2`, and
`|t^{2H} - s^{2H}| ≤ 2H T^{2H-1} |t - s|` if `H > 1/2`.

Conventions: `H` is the Hurst parameter, which the paper takes in `(0, 1)`; the statement here
holds for every `H > 0` and is stated so (it includes the paper's range). Powers are
`Real.rpow`.

Credit: @yhay81

Not stated: the paper's convergence results for the numerical schemes and its conjecture on the
observed rate.
-/

namespace OMA.S_arxiv_2404_07013

theorem main : ∀ H T t s : ℝ, 0 < H → t ∈ Set.Icc 0 T → s ∈ Set.Icc 0 T →
    (H ≤ 1 / 2 → |t ^ (2 * H) - s ^ (2 * H)| ≤ |t - s| ^ (2 * H)) ∧
    (1 / 2 < H → |t ^ (2 * H) - s ^ (2 * H)| ≤ 2 * H * T ^ (2 * H - 1) * |t - s|) := by
  sorry

end OMA.S_arxiv_2404_07013
