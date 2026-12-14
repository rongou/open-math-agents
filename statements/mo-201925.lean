import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Smoothing operator on S¹ raising regularity by exactly one

Source: https://mathoverflow.net/questions/201925

The asker asks whether there exists a smoothing operator `S : C^k(M) → C^{k+1}(M)` on a manifold `M`
satisfying:
(1) if `S(f)` is `C^{k+2}`, then `f` is `C^{k+1}` (it does not smooth too much),
(2) if `f` is `C^∞`, then so is `S(f)`,
(3) `f` and `S(f)` are `C^k`-close.

As pointed out by Anton Petrunin in the comments for `M = S¹` (modeled as `2π`-periodic functions
on `ℝ`), given any `2π`-periodic `C^∞` smoothing `σ` of `f` and a nonzero real parameter `ε`, the
operator
`S(f)(x) = σ(x) + ε * ∫ t in 0..x, (f t - avg f)`
where `avg f = (2π)⁻¹ * ∫ t in 0..2π, f t` is `2π`-periodic, maps `C^k` to `C^{k+1}`, satisfies
(1) and (2), and satisfies (3) whenever `σ` is `C^k`-close to `f` and `|ε|` is sufficiently small.

Credit: @yhay81

Not stated: higher-dimensional or non-compact manifolds `M`, or constructing a global continuous
`C^∞`-approximation operator `σ` on `C^k(S¹)`.
-/

namespace OMA.S_mo_201925

noncomputable def avg (f : ℝ → ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), f t

noncomputable def petruninSmooth (σ : ℝ → ℝ) (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  σ x + ε * ∫ t in (0 : ℝ)..x, (f t - avg f)

theorem main :
    ∀ (k : ℕ) (f σ : ℝ → ℝ),
      Function.Periodic f (2 * Real.pi) →
      ContDiff ℝ (k : ℕ∞) f →
      Function.Periodic σ (2 * Real.pi) →
      ContDiff ℝ (⊤ : ℕ∞) σ →
      (∀ ε : ℝ, ε ≠ 0 →
        Function.Periodic (petruninSmooth σ ε f) (2 * Real.pi) ∧
        ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (petruninSmooth σ ε f) ∧
        (ContDiff ℝ ((k + 2 : ℕ) : ℕ∞) (petruninSmooth σ ε f) →
          ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) f) ∧
        (ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) (petruninSmooth σ ε f))) ∧
      (∀ δ : ℝ, 0 < δ →
        (∀ j ≤ k, ∀ x : ℝ, |iteratedDeriv j σ x - iteratedDeriv j f x| < δ / 2) →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < |ε| → |ε| < ε₀ →
          ∀ j ≤ k, ∀ x : ℝ,
            |iteratedDeriv j (petruninSmooth σ ε f) x - iteratedDeriv j f x| < δ) := by
  sorry

end OMA.S_mo_201925
