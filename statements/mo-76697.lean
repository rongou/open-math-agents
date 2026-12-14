import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# MathOverflow 76697: Global optimality in a constrained calculus-of-variations problem

For `B > 0`, `0 < a < 1`, and positive integers `h ≥ 1`, `k > 2`, the spherical-cap profile
`w(t) = √(B² / (1 - a²) - t²) - a B / √(1 - a²)` minimizes the capillary-type functional
`∫₀ᴮ (√(1 + (u'(t))²) - a) u(t)^(k - 1) t^(h - 1) dt` among all `C¹` positive profiles `u` on
`[0, B]` with `u(B) = 0` and the same weighted volume `∫₀ᴮ u(t)^k t^(h - 1) dt`.
-/

namespace OMA.S_mo_76697

theorem main :
    ∀ (B a : ℝ) (h k : ℕ),
      0 < B → 0 < a → a < 1 → 1 ≤ h → 2 < k →
      let w : ℝ → ℝ := fun t =>
        Real.sqrt (B ^ 2 / (1 - a ^ 2) - t ^ 2) - a * B / Real.sqrt (1 - a ^ 2)
      ∀ (u u' : ℝ → ℝ),
        ContinuousOn u (Set.Icc 0 B) →
        ContinuousOn u' (Set.Icc 0 B) →
        (∀ t ∈ Set.Ioo 0 B, HasDerivAt u (u' t) t) →
        (∀ t ∈ Set.Ico 0 B, 0 < u t) →
        u B = 0 →
        (∫ t in (0 : ℝ)..B, u t ^ k * t ^ (h - 1)) =
          (∫ t in (0 : ℝ)..B, w t ^ k * t ^ (h - 1)) →
        (∫ t in (0 : ℝ)..B,
            (Real.sqrt (1 + (deriv w t) ^ 2) - a) * w t ^ (k - 1) * t ^ (h - 1)) ≤
          (∫ t in (0 : ℝ)..B,
            (Real.sqrt (1 + (u' t) ^ 2) - a) * u t ^ (k - 1) * t ^ (h - 1)) := by
  sorry

end OMA.S_mo_76697
