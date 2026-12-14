import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# H² regularity and even reflection for the Neumann problem -Δu + u = f on a cube

Source: https://mathoverflow.net/questions/224470
Credit: @yhay81

The question considers the Neumann boundary value problem `-Δu + u = f` on a cube
with `∂_ν u = 0` on `∂Ω`, and asks whether even reflection across the boundary faces
yields full `W^{2,p}` / `H²` regularity.

In 1D on `[0, L]` (`L > 0`), for any `C²` solution of `-u'' + u = f` with Neumann
boundary conditions `u'(0) = u'(L) = 0`, we prove:
1. The exact `H²` energy identity
   `∫_0^L (u'')² + 2 ∫_0^L (u')² + ∫_0^L u² = ∫_0^L f²`,
   hence the `H²` a priori bound `∫_0^L ((u'')² + (u')² + u²) ≤ ∫_0^L f²`.
2. Even-reflection `C²` extension across the boundary `x = 0`: the even extension
   `ũ(x) = u(|x|)` on `(-L, L)` is twice differentiable everywhere on `(-L, L)` with
   first derivative `ũ'(x) = if 0 ≤ x then u'(x) else -u'(-x)` and second derivative
   `ũ''(x) = u''(|x|)`, satisfying `-ũ''(x) + ũ(x) = f(|x|)` for all `x ∈ (-L, L)`.
-/

namespace OMA.S_mo_224470

open MeasureTheory

/-- Exact `H²` energy identity and `C²` even-reflection extension across `x = 0` for
a Neumann solution of `-u'' + u = f` on `[0, L]`. -/
theorem main :
    ∀ (L : ℝ) (f u u' u'' : ℝ → ℝ),
      0 < L →
      ContinuousOn u'' (Set.Icc 0 L) →
      (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt u (u' x) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt u' (u'' x) x) →
      u' 0 = 0 →
      u' L = 0 →
      (∀ x ∈ Set.Icc (0 : ℝ) L, -u'' x + u x = f x) →
      ((∫ x in (0 : ℝ)..L, u'' x ^ 2) + 2 * (∫ x in (0 : ℝ)..L, u' x ^ 2) +
          (∫ x in (0 : ℝ)..L, u x ^ 2) = ∫ x in (0 : ℝ)..L, f x ^ 2) ∧
      (let u_even : ℝ → ℝ := fun x => u |x|
       let u'_odd : ℝ → ℝ := fun x => if 0 ≤ x then u' x else -u' (-x)
       ∀ x ∈ Set.Ioo (-L) L,
         HasDerivAt u_even (u'_odd x) x ∧
         HasDerivAt u'_odd (u'' |x|) x ∧
         -u'' |x| + u_even x = f |x|) := by
  sorry

end OMA.S_mo_224470
