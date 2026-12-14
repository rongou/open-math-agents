import Mathlib

/-!
# Isometric embeddings between Hardy spaces of the disc

Source: https://mathoverflow.net/questions/478743

Question: S. Kwapień and A. Pełczyński, Some linear topological properties of the Hardy spaces
`H^p`, Compositio Math. 33 (1976), 261–288, Problem 4.2 (p. 285), ask in particular whether `H^p`
is isometrically isomorphic to a subspace of `H^q` when `1 ≤ q < p ≤ 2`. The MathOverflow question
asks whether, for `1 ≤ q < p < 2`, the Hardy space `H^p` of the unit disc embeds isometrically into
`H^q`. `main` states that it does: for all real `p`, `q` with `1 ≤ q < p < 2` there is a
complex-linear isometry from `H^p` into `H^q`.

Conventions:
* `H^p` is the space of holomorphic `f` on the open unit disc `𝔻` with finite norm
  `‖f‖_p = sup_{0 ≤ r < 1} ((2π)⁻¹ ∫_0^{2π} |f(r e^{iθ})|^p dθ)^{1/p}`. The norm is valued in
  `ℝ≥0∞`, so finiteness is part of membership.
* Elements are represented by functions `ℂ → ℂ`, and values off `𝔻` play no role in membership or
  norm. An embedding is a map `T` of functions that sends `H^p` into `H^q`, is additive and
  `ℂ`-homogeneous on `H^p`, and preserves the norms. A norm-zero difference vanishes on `𝔻`, so such
  a `T` restricts to a linear isometry between the classical spaces; conversely, a classical
  embedding extended by zero off `𝔻` gives such a `T`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_478743

open Real

/-- The Hardy norm `sup_{0 ≤ r < 1} ((2π)⁻¹ ∫_0^{2π} |f(r e^{iθ})|^p dθ)^{1/p}`, valued in
`ℝ≥0∞`. -/
noncomputable def hardyNorm (p : ℝ) (f : ℂ → ℂ) : ENNReal :=
  ⨆ r ∈ Set.Ico (0 : ℝ) 1,
    ENNReal.ofReal (((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖f (circleMap 0 r θ)‖ ^ p) ^ (1 / p))

/-- `f` belongs to the Hardy space `H^p` of the open unit disc: it is holomorphic on the disc and
has finite Hardy norm. -/
def IsHardy (p : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ hardyNorm p f < ⊤

theorem main :
    ∀ p q : ℝ, 1 ≤ q → q < p → p < 2 →
      ∃ T : (ℂ → ℂ) → (ℂ → ℂ),
        (∀ f, IsHardy p f → IsHardy q (T f)) ∧
        (∀ f g, IsHardy p f → IsHardy p g → T (f + g) = T f + T g) ∧
        (∀ (c : ℂ) f, IsHardy p f → T (c • f) = c • T f) ∧
        (∀ f, IsHardy p f → hardyNorm q (T f) = hardyNorm p f) := by
  sorry

end OMA.S_mo_478743
