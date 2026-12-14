import Mathlib

/-!
# Lower bounds on nonzero arguments of two algebraic powers

Source: https://mathoverflow.net/questions/11212
Reference: J.-H. Evertse, On sums of S-units and linear recurrences,
https://www.numdam.org/item/CM_1984__53_2_225_0/

For equal moduli, divide by the common modulus to the nth power.
The imaginary part is then a sum of four algebraic unit-modulus
exponential terms. When nonzero, choose a minimal nonvanishing
subsum with the same value and apply the S-unit lower bound.
A negative real sum has argument π. With unequal moduli the
example 1 + i/2^n shows that exponential decay is possible.
-/

namespace OMA.S_mo_11212

theorem main :
    (∀ (a u v : ℂ), IsAlgebraic ℚ a → IsAlgebraic ℚ u → IsAlgebraic ℚ v →
      ‖u‖ = ‖v‖ →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
        let θ := Complex.arg (a * u ^ n + v ^ n)
        θ ≠ 0 → Real.exp (-ε * (n : ℝ)) < |θ|) ∧
    (∀ n : ℕ,
      let θ := Complex.arg (Complex.I * (1 / 2 : ℂ) ^ n + 1)
      0 < θ ∧ θ ≤ (1 / 2 : ℝ) ^ n) := by
  sorry

end OMA.S_mo_11212
