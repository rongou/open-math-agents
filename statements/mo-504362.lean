import Mathlib

namespace OMA.S_mo_504362

/-- For any `L_f`-Lipschitz function `f : ℝ → ℝ` supported on `[0, 1]` and any integer `n ≥ 1`,
there exists a mean-zero, unit-`L¹`-norm, `(π² n)`-Lipschitz function `g : ℝ → ℝ` supported on
`[0, 1]` whose convolution with `f` has `L¹` norm at most `2 L_f / n`. In particular, for fixed
`f`, the infimum of `‖f * g‖₁` over mean-zero unit-`L¹`-norm `L_g`-Lipschitz functions on `[0, 1]`
decays at least as fast as `O(L_f / L_g)` as `L_g → ∞`. -/
theorem main :
    ∀ (L_f : ℝ) (hL : 0 ≤ L_f) (f : ℝ → ℝ),
      (∀ x y : ℝ, |f x - f y| ≤ L_f * |x - y|) →
      (∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f x = 0) →
      ∀ n : ℕ, 1 ≤ n →
        ∃ g : ℝ → ℝ,
          (∀ x y : ℝ, |g x - g y| ≤ Real.pi ^ 2 * n * |x - y|) ∧
          (∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → g x = 0) ∧
          (∫ x in (0 : ℝ)..1, g x = 0) ∧
          (∫ x in (0 : ℝ)..1, |g x| = 1) ∧
          (∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) 2 → ∫ x in (0 : ℝ)..1, f (t - x) * g x = 0) ∧
          (∫ t in (0 : ℝ)..2, |∫ x in (0 : ℝ)..1, f (t - x) * g x| ≤ 2 * L_f / n) := by
  sorry

end OMA.S_mo_504362
