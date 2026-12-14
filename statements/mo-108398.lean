import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Explicit parameter-dependent L∞ upper bound for a 1D periodic elliptic PDE

Source: https://mathoverflow.net/questions/108398
Credit: @yhay81

The question asks for explicit parameter-dependent `L∞` upper bounds (in terms of the
ellipticity lower bound `λ(r)` and right-hand side `f(·, r)`) for the mean-zero
periodic solution `u` of the divergence-form elliptic equation
`-∇ · (a(x, r) ∇u) = f(x, r)` on `[0, 1]^n` with `a ≥ λ(r) > 0`.

In dimension `n = 1`, for any periodic `C¹` solution `u` of `-(a u')' = f` on `[0, 1]`
with `∫_0^1 u = 0` and `a(x) ≥ λ > 0`, we prove the explicit bound
`|u(x)| ≤ √(∫_0^1 (u')²) ≤ (1 / λ) √(∫_0^1 f²)` for every `x ∈ [0, 1]`.
-/

namespace OMA.S_mo_108398

open MeasureTheory

/-- Explicit `L∞` upper bound `|u(x)| ≤ (1 / λ) √(∫_0^1 f²)` for a periodic mean-zero
solution of the 1D elliptic equation `-(a u')' = f` on `[0, 1]` with `a ≥ λ > 0`. -/
theorem main :
    ∀ (lam : ℝ) (a f u u' : ℝ → ℝ),
      0 < lam →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, lam ≤ a x) →
      ContinuousOn a (Set.Icc 0 1) →
      ContinuousOn f (Set.Icc 0 1) →
      ContinuousOn u' (Set.Icc 0 1) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' x) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => a t * u' t) (-f x) x) →
      u 0 = u 1 →
      a 0 * u' 0 = a 1 * u' 1 →
      ∫ t in (0 : ℝ)..1, u t = 0 →
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |u x| ≤ Real.sqrt (∫ t in (0 : ℝ)..1, u' t ^ 2) ∧
        Real.sqrt (∫ t in (0 : ℝ)..1, u' t ^ 2) ≤
          (1 / lam) * Real.sqrt (∫ t in (0 : ℝ)..1, f t ^ 2) := by
  sorry

end OMA.S_mo_108398
