import Mathlib

/-!
# Disconnected or poorly connected graphs in sport ratings systems

Source: https://mathoverflow.net/questions/25759
Credit: @marcusbuffett
-/

namespace OMA.S_mo_25759

open scoped BigOperators

/-- In the logistic paired-comparison model, the population win probabilities
on the observed edges determine a pairwise skill difference exactly when the
players are in the same connected component of the comparison graph. -/
theorem main : ∀ (V : Type) (G : SimpleGraph V) (x y : V),
    G.Reachable x y ↔
      ∀ s t : V → ℝ,
        (∀ ⦃u v⦄, G.Adj u v →
          1 / (1 + Real.exp (s v - s u)) = 1 / (1 + Real.exp (t v - t u))) →
        s x - s y = t x - t y := by sorry

end OMA.S_mo_25759
