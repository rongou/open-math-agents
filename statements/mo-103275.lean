import Mathlib

/-!
# Positivity of the linear Brownian equation's integrating-factor solution

Source: https://mathoverflow.net/questions/103275

For dY = dt + Y dW with Y(0)=0, Itô's integrating factor gives
Y(t) = exp(W(t)-t/2) times the integral of exp(-W(s)+s/2) from
0 to t. We state the pathwise result for this explicit solution.
The integrand is positive, so a continuous driving path has no
positive zero time. The infimum of the empty hitting-time set
is infinity.
-/

namespace OMA.S_mo_103275

noncomputable def solution (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (w t - t / 2) * (∫ s in (0 : ℝ)..t, Real.exp (-w s + s / 2))

theorem main :
    ∀ w : ℝ → ℝ, Continuous w →
      solution w 0 = 0 ∧ ∀ t : ℝ, 0 < t → 0 < solution w t := by
  sorry

end OMA.S_mo_103275
