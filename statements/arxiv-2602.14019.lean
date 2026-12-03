import Mathlib

/-!
# A Gronwall-type inequality with the weight `(1 + s)^{μ - 1/2}`

Source: https://arxiv.org/abs/2602.14019, Lemma `lem-Gronwall-1` (Fei Hou, Huicheng Yin and
Meng Yuan, "Long time smooth solutions of 2-D quadratic quasilinear wave equations in exterior
domains with Neumann boundary conditions"): for non-negative constants `μ ∈ [0, 1/2)`,
`A, B, C, D` with `B > 0` and a function `f(t) ≥ 0` satisfying
`f(t) ≤ A + B ∫_0^t f(s) ds / (1 + s)^{1/2-μ} + C (1 + t)^D`, it holds
`f(t) ≤ e^{B/(μ+1/2) (1+t)^{μ+1/2}} [A + C (1 + t)^D]`.

Conventions: `t ≥ 0` throughout (the inequality is assumed and concluded for every `t ≥ 0`),
real powers are `Real.rpow`, and the integral is the interval integral. The paper does not
say what regularity `f` has; here `f` is assumed continuous on `[0, ∞)`, so that the integral is
defined (the paper's proof differentiates it).

Not stated: the paper's long-time existence results for quasilinear wave equations.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2602_14019

/-- The Gronwall-type bound of the lemma, for `f` continuous and non-negative on `[0, ∞)`. -/
theorem main : ∀ (μ A B C D : ℝ) (f : ℝ → ℝ), 0 ≤ μ → μ < 1 / 2 → 0 ≤ A → 0 < B → 0 ≤ C → 0 ≤ D →
    ContinuousOn f (Set.Ici 0) → (∀ t, 0 ≤ t → 0 ≤ f t) →
    (∀ t, 0 ≤ t → f t ≤ A + B * (∫ s in (0 : ℝ)..t, f s / (1 + s) ^ (1 / 2 - μ)) +
      C * (1 + t) ^ D) →
    ∀ t, 0 ≤ t → f t ≤ Real.exp (B / (μ + 1 / 2) * (1 + t) ^ (μ + 1 / 2)) * (A + C * (1 + t) ^ D) := by
  sorry

end OMA.S_arxiv_2602_14019
