import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Helmholtz decomposition and regularity in the Stokes equation (`D(A) ⊂ D^{α,s}`)

Source: https://mathoverflow.net/questions/136735
Credit: @yhay81

For the Stokes operator `A_q = -P_q Δ` on `L_σ^q(Ω)` and the real-interpolation space
`D_q^{α,s} = { v ∈ L_σ^q : ∫_0^∞ ‖t^{1-α} A_q e^{-t A_q} v‖_q^s dt / t < ∞ }`
(`0 < α < 1`, `s ≥ 1`), the question asks whether `{ v ∈ C_0^∞(Ω)^n : div v = 0 } ⊂ D_q^{α,s}`.

Since every divergence-free `C_0^∞` vector field lies in the domain `D(A_q)` and the Stokes
semigroup is bounded analytic (`‖e^{-t A_q}‖ ≤ M` and `‖t A_q e^{-t A_q}‖ ≤ M` for `t > 0`),
the orbit `g(t) := A_q e^{-t A_q} v` satisfies `‖g(t)‖ ≤ M ‖A_q v‖` and `t ‖g(t)‖ ≤ M ‖v‖`.
We prove that for any normed space `X`, any `0 < α < 1`, `1 ≤ s`, and any continuous orbit
`g : ℝ → X` on `(0, ∞)` obeying these two analytic-semigroup bounds, the interpolation integral
converges (`IntegrableOn`) and satisfies
`∫_{t ∈ (0, ∞)} ‖t^{1-α} • g t‖^s / t dt ≤ (M ‖Av‖)^s / ((1 - α) s) + (M ‖v‖)^s / (α s)`.
-/

namespace OMA.S_mo_136735

open MeasureTheory Set

theorem main :
    ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (α s M normV normAv : ℝ) (g : ℝ → X),
      0 < α → α < 1 → 1 ≤ s → 0 ≤ M → 0 ≤ normV → 0 ≤ normAv →
      ContinuousOn g (Ioi (0 : ℝ)) →
      (∀ t : ℝ, 0 < t → ‖g t‖ ≤ M * normAv) →
      (∀ t : ℝ, 0 < t → t * ‖g t‖ ≤ M * normV) →
      IntegrableOn (fun t : ℝ => ‖t ^ (1 - α) • g t‖ ^ s / t) (Ioi (0 : ℝ)) volume ∧
      (∫ t in Ioi (0 : ℝ), ‖t ^ (1 - α) • g t‖ ^ s / t) ≤
        (M * normAv) ^ s / ((1 - α) * s) + (M * normV) ^ s / (α * s) := by
  sorry

end OMA.S_mo_136735
