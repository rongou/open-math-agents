import Mathlib

namespace OMA.S_mo_180380

/-- A scalar real special case of MathOverflow 180380. For constant `A = a`
use the endpoint-vanishing perturbation `B(t) = t(T-t)`. The displayed
exponential solves `U' = (a + ε B) U` with `U(0) = 1`, and the theorem
computes the first variation of the scalar trace objective `o * U(T)`.
Matrix-valued noncommuting coefficients and the general extremum problem
are not formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ a T o : ℝ,
    (∀ ε t : ℝ,
      HasDerivAt (fun s : ℝ => Real.exp (a*s + ε*(T*s^2/2 - s^3/3)))
        ((a + ε*t*(T-t)) * Real.exp (a*t + ε*(T*t^2/2 - t^3/3))) t) ∧
    (∀ ε : ℝ, Real.exp (a*0 + ε*(T*0^2/2 - 0^3/3)) = 1) ∧
    (0*(T-0) = 0 ∧ T*(T-T) = 0) ∧
    HasDerivAt (fun ε : ℝ => o * Real.exp (a*T + ε*(T*T^2/2 - T^3/3)))
      (o * Real.exp (a*T) * T^3/6) 0 := by
  sorry

end OMA.S_mo_180380