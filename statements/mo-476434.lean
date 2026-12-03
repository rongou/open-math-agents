import Mathlib

/-!
# Superlinear and sublinear moduli of continuity

Source: https://mathoverflow.net/questions/476434
Credit: @marcusbuffett
-/

open scoped NNReal

namespace OMA.S_mo_476434

/-- At scale δ the optimal modulus is bounded by B exactly when every pair
in the domain at distance at most δ has output distance at most B. -/
def scaleBound {X : Type*} [PseudoMetricSpace X] (s : Set X) (f : X → ℝ)
    (δ B : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ δ → dist (f x) (f y) ≤ B

/-- On a convex subset of a real normed space, the optimal modulus divided
by the scale tends to zero exactly for constant functions, and tends to
infinity exactly when no finite Lipschitz constant exists. The limit
conditions are written in terms of upper bounds on the optimal modulus. -/
theorem main :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (s : Set X) (f : X → ℝ),
      Convex ℝ s →
      ((∀ K > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ δ, 0 < δ → δ < ε →
          scaleBound s f δ (K * δ)) ↔ ∀ x ∈ s, ∀ y ∈ s, f x = f y) ∧
      ((∀ K > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ δ, 0 < δ → δ < ε →
          ¬ scaleBound s f δ (K * δ)) ↔ ¬ ∃ K : ℝ≥0, LipschitzOnWith K f s) := by
  sorry

end OMA.S_mo_476434
