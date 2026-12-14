import Mathlib

/-!
# Radius of convergence to be proved more precisely (differential equation)

Source: https://mathoverflow.net/questions/119009
Credit: @bry789123-star

The post considers `r'^2 + r^2 = (k t)^2`, `r(0) = 0`, and states that the power series
solution `r(t) = ∑_{n ≥ 1} R_{2n} t^{2n}` has coefficients given by `R_2 = k/2`, `R_4 = -k/32`
and, for `n = 3, 4, …`,
`R_{2n} = -R_{2n-2}/(8n) - 1/(4kn) ∑_{i=1}^{n-2} (R_{2i} + 4(i+1)(n-i) R_{2i+2}) R_{2n-2i}`.
Stated here: the formal power series with these coefficients has zero constant term and
satisfies the equation in `ℝ⟦X⟧` (`R m` below is the post's `R_m`).
The post's actual question, the radius of convergence of this series, is not what is stated.
-/

namespace OMA.S_mo_119009

theorem main : ∀ (k : ℝ) (R : ℕ → ℝ),
    R 2 = k / 2 → R 4 = -k / 32 →
    (∀ n : ℕ, 3 ≤ n →
      R (2 * n) = -R (2 * n - 2) / (8 * n) - 1 / (4 * k * n) *
        ∑ i ∈ Finset.Icc 1 (n - 2),
          (R (2 * i) + 4 * (i + 1) * (n - i) * R (2 * i + 2)) * R (2 * n - 2 * i)) →
    ∀ r : PowerSeries ℝ,
      (∀ m : ℕ, PowerSeries.coeff m r = if Even m ∧ 2 ≤ m then R m else 0) →
      PowerSeries.constantCoeff r = 0 ∧
        (PowerSeries.derivative ℝ r) ^ 2 + r ^ 2 =
          PowerSeries.C (k ^ 2) * PowerSeries.X ^ 2 := by
  sorry

end OMA.S_mo_119009
