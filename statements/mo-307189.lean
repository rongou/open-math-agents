import Mathlib

/-!
# Nevanlinna functions of the exponential at infinity

Source: https://mathoverflow.net/questions/307189 ("compare N(f,a,r) with T(f,r)"), question
body. Checking elementary functions, the asker writes for `f(z) = e^z`: "By a simple
calculation, `N(f,∞,r) = 0`, …, `T(f,r) = r/π`." This statement covers those two values.

Conventions: `N(f,∞,r)` is Mathlib's logarithmic counting function of the poles,
`ValueDistribution.logCounting f ⊤`, and the Nevanlinna characteristic `T(f,r)` is
`ValueDistribution.characteristic f ⊤ = proximity f ⊤ + logCounting f ⊤`, where
`proximity f ⊤ r` is the circle average of `log⁺ ‖f‖` over the circle of radius `r` about `0`.
The radius is taken positive.

Credit: @yhay81

Not covered: the asker's third value `N(e^z, a, r) = r/π + O(log r)` for `a ≠ 0`, and the
main, open-ended question about the ratio `N(f,a,r)/T(f,r)` for general `f`.
-/

namespace OMA.S_mo_307189

theorem main : ∀ r : ℝ, 0 < r →
    ValueDistribution.logCounting Complex.exp ⊤ r = 0 ∧
      ValueDistribution.characteristic Complex.exp ⊤ r = r / Real.pi := by
  sorry

end OMA.S_mo_307189
