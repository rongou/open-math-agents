import Mathlib

/-!
# Asymptotics of f from t^ν f'(t) → a

Source: https://arxiv.org/abs/2501.05437, Lemma (label `lem:mu_ode3`) (Mark Haskins, Rowan
Juneman and Johannes Nordström, "Sp(2)-invariant Laplacian solitons")

Let `ν > 1` and `a ∈ ℝ`, and suppose that `t^ν df/dt → a` as `t → ∞`. Then `f` has a limit
`f_∞`, and `t^{ν-1} (f - f_∞) → a / (1 - ν)`.

Conventions: `f : ℝ → ℝ` is differentiable for all large `t`, with derivative `f' t`
(`HasDerivAt f (f' t) t` eventually along `atTop`), the powers are `Real.rpow`, and the limits
are along `atTop`.

Credit: @yhay81

Not stated: the paper's results on `Sp(2)`-invariant Laplacian solitons.
-/

namespace OMA.S_arxiv_2501_05437

open Filter Topology

theorem main : ∀ (f f' : ℝ → ℝ) (ν a : ℝ), 1 < ν →
    (∀ᶠ t in atTop, HasDerivAt f (f' t) t) →
    Tendsto (fun t => t ^ ν * f' t) atTop (𝓝 a) →
    ∃ L : ℝ, Tendsto f atTop (𝓝 L) ∧
      Tendsto (fun t => t ^ (ν - 1) * (f t - L)) atTop (𝓝 (a / (1 - ν))) := by
  sorry

end OMA.S_arxiv_2501_05437
