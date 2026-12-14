import Mathlib

/-!
# Solutions to ODE/SDE with singular coefficients $dX_t = -X_t/t \, dt + g\,dW_t$

Source: https://mathoverflow.net/questions/466820
Credit: @Aryan-Poonacha

Are these all the possible solutions?
This is the deterministic case g=0 on the stated positive half-line. The later questions about general theory, the stochastic equation at zero, and references are omitted. The source had no accepted answer on 2026-11-29.
The answer and proof here are this submission's own.
-/

namespace OMA.S_mo_466820

theorem main :
    ∀ X : ℝ → ℝ,
      (∀ t : ℝ, 0 < t → HasDerivAt X (-(X t) / t) t) ↔
        ∃ c : ℝ, ∀ t : ℝ, 0 < t → X t = c / t := by
  sorry

end OMA.S_mo_466820
