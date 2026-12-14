import Mathlib

/-!
# Solving the quintic using the eta quotients $\frac{\eta(\tau)}{\eta(2\tau)},\,\frac{\eta(\tau)}{\eta(3\tau)},\,\frac{\eta(\tau)}{\eta(4\tau)},$ etc?

Source: https://mathoverflow.net/questions/482888
Credit: @bry789123-star

The post starts from the Euler form `x^5 + 5 α x^2 - α = 0` of the quintic and states that its
discriminant is `D = 5^5 α^4 (1 - 108 α^2)`. This is what is stated here, for every complex `α`,
with Mathlib's `Polynomial.discr` (the standard discriminant of a polynomial).
The post's wider question (a quintic formula from eta quotients for `m = 7, 13`) is not stated.
-/

namespace OMA.S_mo_482888

theorem main : ∀ α : ℂ,
    Polynomial.discr
      (Polynomial.X ^ 5 + Polynomial.C (5 * α) * Polynomial.X ^ 2 - Polynomial.C α : Polynomial ℂ)
      = 5 ^ 5 * α ^ 4 * (1 - 108 * α ^ 2) := by
  sorry

end OMA.S_mo_482888
