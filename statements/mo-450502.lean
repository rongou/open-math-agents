import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Backward comparison principle for ODEs (deterministic case of inverse SDE comparison)

Source: https://mathoverflow.net/questions/450502

The asker considers two SDEs
`dX_t = b⁻(t, X_t) dt + a(t, X_t) dW_t`, `dY_t = b⁺(t, Y_t) dt + a(t, Y_t) dW_t`
with `b⁻ < b⁺` pointwise, and asks whether conditioning on equal terminal values `X_t = Y_t`
forces the reverse comparison `X_s ≥ Y_s` for all `0 ≤ s ≤ t`.

This statement formalizes the deterministic / zero-noise (and additive-noise pathwise) case:
if `f, g : ℝ → ℝ` satisfy the ODEs `f'(s) = b⁻(s, f(s))` and `g'(s) = b⁺(s, g(s))` on `[0, t]`
with `b⁻(s, x) < b⁺(s, x)` everywhere and equal terminal values `f(t) = g(t)`, then
`f(s) ≥ g(s)` for all `s ∈ [0, t]`.

Credit: @yhay81

Not stated: the stochastic case with non-constant diffusion `a(t, x) dW_t` and regular conditional
probabilities given `X_t = Y_t`.
-/

namespace OMA.S_mo_450502

theorem main :
    ∀ (t : ℝ) (b₁ b₂ : ℝ → ℝ → ℝ) (f g : ℝ → ℝ),
      0 ≤ t →
      (∀ s x, b₁ s x < b₂ s x) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (b₁ s (f s)) s) →
      (∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (b₂ s (g s)) s) →
      f t = g t →
      ∀ s ∈ Set.Icc (0 : ℝ) t, g s ≤ f s := by
  sorry

end OMA.S_mo_450502
