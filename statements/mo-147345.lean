import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Mul

/-!
# Conservation of total mass for a continuous-time master equation

Source: https://mathoverflow.net/questions/147345 (question body).
Conventions: On a finite state space `Fin n`, a continuous-time master equation `p'(t) = H *ᵥ p(t)`
is driven by a rate matrix `H : Matrix (Fin n) (Fin n) ℝ` whose columns sum to zero
(`∀ j, ∑ i, H i j = 0`). This formalizes the conservation of total mass: any differentiable
solution `p : ℝ → Fin n → ℝ` has constant coordinate sum `∑ i, p t i = ∑ i, p 0 i` for all `t : ℝ`.
Credit: @yhay81

Not stated here: time-inhomogeneous master equations `H(t)` and generalized Markov processes on
higher-dimensional CW complexes.
-/

namespace OMA.S_mo_147345

/-- For any zero-column-sum matrix `H : Matrix (Fin n) (Fin n) ℝ` and any differentiable solution
`p : ℝ → Fin n → ℝ` to the master equation `p'(t) = H *ᵥ p(t)`, the total mass `∑ i, p t i` is
constant in `t`. -/
theorem main :
    ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) (p : ℝ → Fin n → ℝ),
      (∀ j : Fin n, ∑ i : Fin n, H i j = 0) →
      (∀ i : Fin n, Differentiable ℝ (fun t => p t i)) →
      (∀ (t : ℝ) (i : Fin n), deriv (fun s => p s i) t = (H.mulVec (p t)) i) →
      ∀ t : ℝ, ∑ i : Fin n, p t i = ∑ i : Fin n, p 0 i := by
  sorry

end OMA.S_mo_147345
