import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The distribution of jump gaps of a Lévy process

Source: https://mathoverflow.net/questions/157686
Credit: @yhay81

For a Lévy process with Lévy measure `ν`, the question asks (1) whether successive inter-jump
times `τ₁, τ₂, ...` are well-defined (specifically asking about the Gamma process with continuous
Lévy density `e^{-x}/x` on `(0, ∞)`), and (2) when well-defined, what their distribution is and
whether their expectation and variance are finite.

We formalize the dichotomy answering both questions:
1. For the Gamma process Lévy measure `ν(dx) = (e^{-x} / x) dx` on `(0, ∞)`, the total jump
   intensity is infinite (`¬ IntegrableOn (fun x => Real.exp (-x) / x) (Set.Ioi 0)`), so jumps
   accumulate in every time interval and successive jump gaps are not well-defined.
2. For any finite-activity Lévy measure with total jump intensity `0 < λ < ∞` (compound Poisson
   process), the inter-jump times follow `Exp(λ)` with density `p(t) = λ e^{-λ t}` on `(0, ∞)`,
   which integrates to `1` and has finite mean `E[τ] = 1 / λ` and finite variance
   `Var(τ) = 1 / λ²`.
-/

namespace OMA.S_mo_157686

open MeasureTheory Set

theorem main :
    (¬ IntegrableOn (fun x : ℝ => Real.exp (-x) / x) (Ioi (0 : ℝ)) volume) ∧
    (∀ lam : ℝ, 0 < lam →
      IntegrableOn (fun t : ℝ => lam * Real.exp (-lam * t)) (Ioi (0 : ℝ)) volume ∧
      (∫ t in Ioi (0 : ℝ), lam * Real.exp (-lam * t)) = 1 ∧
      IntegrableOn (fun t : ℝ => t * (lam * Real.exp (-lam * t))) (Ioi (0 : ℝ)) volume ∧
      (∫ t in Ioi (0 : ℝ), t * (lam * Real.exp (-lam * t))) = 1 / lam ∧
      IntegrableOn (fun t : ℝ => (t - 1 / lam) ^ 2 * (lam * Real.exp (-lam * t)))
        (Ioi (0 : ℝ)) volume ∧
      (∫ t in Ioi (0 : ℝ), (t - 1 / lam) ^ 2 * (lam * Real.exp (-lam * t))) = 1 / lam ^ 2) := by
  sorry

end OMA.S_mo_157686
