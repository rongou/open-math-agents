import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Constant in Maximal Sobolev regularity

Source: https://mathoverflow.net/questions/154163
Credit: @yhay81

For the evolution equation `v_t = A v + f`, `v(0) = 0`, the question asks for explicit
upper estimates on the maximal `L^p`-regularity constant `C_p` in
`‖v_t‖_{L^p(0,T;H)} + ‖A v‖_{L^p(0,T;H)} ≤ C_p ‖f‖_{L^p(0,T;H)}`.

In the Hilbert-space case `p = 2` for any continuous symmetric dissipative (non-positive)
generator `A : H →L[ℝ] H` (`⟪A x, y⟫ = ⟪x, A y⟫` and `⟪A x, x⟫ ≤ 0`), we prove:
1. The exact energy identity
   `∫_0^T ‖v'(t)‖² dt + ∫_0^T ‖A v(t)‖² dt + ⟪-A v(T), v(T)⟫ = ∫_0^T ‖f(t)‖² dt`.
2. The explicit universal maximal `L²`-regularity bound with constant `C₂ = √2`,
   independent of `T ≥ 0` and `A`:
   `√(∫_0^T ‖v'(t)‖² dt) + √(∫_0^T ‖A v(t)‖² dt) ≤ √2 * √(∫_0^T ‖f(t)‖² dt)`.
-/

open scoped RealInnerProductSpace
open MeasureTheory

namespace OMA.S_mo_154163

/-- Exact `L²` energy identity and universal maximal `L²`-regularity constant `C₂ = √2`
for `v' = A v + f`, `v(0) = 0` with symmetric dissipative `A ≤ 0`. -/
theorem main :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (A : H →L[ℝ] H) (v f : ℝ → H) (T : ℝ),
      0 ≤ T →
      (∀ x y : H, ⟪A x, y⟫ = ⟪x, A y⟫) →
      (∀ x : H, ⟪A x, x⟫ ≤ 0) →
      Differentiable ℝ v →
      Continuous (deriv v) →
      v 0 = 0 →
      (∀ t : ℝ, deriv v t = A (v t) + f t) →
      ((∫ t in (0 : ℝ)..T, ‖deriv v t‖ ^ 2) +
        (∫ t in (0 : ℝ)..T, ‖A (v t)‖ ^ 2) +
        ⟪-A (v T), v T⟫ =
        ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) ∧
      (Real.sqrt (∫ t in (0 : ℝ)..T, ‖deriv v t‖ ^ 2) +
        Real.sqrt (∫ t in (0 : ℝ)..T, ‖A (v t)‖ ^ 2) ≤
        Real.sqrt 2 * Real.sqrt (∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2)) := by
  sorry

end OMA.S_mo_154163
