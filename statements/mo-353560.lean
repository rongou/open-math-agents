import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Skew-free translation on the 2-torus is measure-preserving but not ergodic

Source: https://mathoverflow.net/questions/353560, answer ("where $k : (x, y) \mapsto
(x + \alpha, y)$; and Lebesgue is clearly not ergodic for $k$").

In Mathlib, the 1-torus `ℝ / ℤ` is `AddCircle (1 : ℝ)` with its Haar/Lebesgue measure
`MeasureTheory.volume`, and the 2-torus is `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)` with
product measure `MeasureTheory.volume`. We state that for every `α : AddCircle (1 : ℝ)`,
the map `k(x, y) = (x + α, y)` is measure-preserving (`MeasureTheory.MeasurePreserving`)
but not ergodic (`¬ Ergodic`).

Credit: @yhay81

Not stated here: Furstenberg's minimal smooth diffeomorphism `g(x, y) = (x + α, y + φ(x))`
and the question's main problem on absolutely continuous invariant measures for minimal flows
on compact Riemannian manifolds.
-/

namespace OMA.S_mo_353560

open MeasureTheory

theorem main :
    ∀ α : AddCircle (1 : ℝ),
      MeasurePreserving (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => (p.1 + α, p.2))
        volume volume ∧
      ¬ Ergodic (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => (p.1 + α, p.2)) volume := by
  sorry

end OMA.S_mo_353560
