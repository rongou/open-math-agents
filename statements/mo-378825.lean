import Mathlib

namespace OMA.S_mo_378825

/-- The upper half-space in ℝ^(n+1), where the last coordinate y satisfies y > 0. -/
def upperHalfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {p | 0 < p (Fin.last n)}

/-- The weighted Dirichlet energy [U]_a = ∫_{y > 0} y^a ‖∇U‖² dx dy. -/
noncomputable def weightedEnergy (n : ℕ) (a : ℝ)
    (U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : ℝ :=
  ∫ p in upperHalfSpace n, (p (Fin.last n)) ^ a * ‖gradient U p‖ ^ 2

/-- Variational formulation of the Caffarelli–Silvestre elliptic PDE div(y^a ∇V) = 0 on ℝ^n × (0, ∞):
if V is a weak solution (orthogonal in the y^a-weighted inner product to the variation U - V)
and both U, V have finite weighted Dirichlet energy, then V minimizes the weighted energy [·]_a. -/
theorem main : ∀ (n : ℕ) (a : ℝ), -1 < a → a < 1 →
    ∀ (U V : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
    Differentiable ℝ U → Differentiable ℝ V →
    MeasureTheory.IntegrableOn
      (fun p => (p (Fin.last n)) ^ a * ‖gradient U p‖ ^ 2) (upperHalfSpace n) →
    MeasureTheory.IntegrableOn
      (fun p => (p (Fin.last n)) ^ a * ‖gradient V p‖ ^ 2) (upperHalfSpace n) →
    MeasureTheory.IntegrableOn
      (fun p => (p (Fin.last n)) ^ a * ‖gradient (U - V) p‖ ^ 2) (upperHalfSpace n) →
    MeasureTheory.IntegrableOn
      (fun p => (p (Fin.last n)) ^ a * inner ℝ (gradient V p) (gradient (U - V) p))
      (upperHalfSpace n) →
    (∫ p in upperHalfSpace n,
      (p (Fin.last n)) ^ a * inner ℝ (gradient V p) (gradient (U - V) p) = 0) →
    weightedEnergy n a V ≤ weightedEnergy n a U := by
  sorry

end OMA.S_mo_378825
