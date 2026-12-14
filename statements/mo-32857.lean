import Mathlib

namespace OMA.S_mo_32857

/-- Euclidean norm on ℝ². -/
noncomputable def euclidNorm (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

/-- The C¹ (non-C²) function f(x) = x^(3/2) for x > 0 and 0 for x ≤ 0. -/
noncomputable def cuspGraph (x : ℝ) : ℝ :=
  if 0 < x then x * Real.sqrt x else 0

/-- The continuous derivative f'(x) = (3/2) √x for x > 0 and 0 for x ≤ 0. -/
noncomputable def cuspDeriv (x : ℝ) : ℝ :=
  if 0 < x then (3 / 2 : ℝ) * Real.sqrt x else 0

/-- The graph embedding γ(x) = (x, f(x)) into ℝ². -/
noncomputable def gamma (x : ℝ) : ℝ × ℝ :=
  (x, cuspGraph x)

/--
Faithful formalization of MO 32857 (Lipschitz orthonormal frames on submanifolds of ℝⁿ):
Without C² smoothness (extrinsic curvature bound), a C¹ 1-dimensional submanifold of ℝ²
need not admit any Lipschitz unit tangent frame. Specifically, the graph γ(x) = (x, f(x))
of f(x) = x^(3/2) (x > 0), 0 (x ≤ 0) is C¹ everywhere on ℝ, yet admits no Lipschitz
unit tangent vector field v : ℝ → ℝ².
-/
theorem main :
    (∀ x : ℝ, HasDerivAt cuspGraph (cuspDeriv x) x) ∧
    Continuous cuspDeriv ∧
    ∀ (v : ℝ → ℝ × ℝ),
      (∀ x : ℝ, euclidNorm (v x) = 1) →
      (∀ x : ℝ, ∃ c : ℝ, v x = (c, c * cuspDeriv x)) →
      ¬ ∃ L : ℝ, ∀ x y : ℝ, euclidNorm (v x - v y) ≤ L * euclidNorm (gamma x - gamma y) := by
  sorry

end OMA.S_mo_32857
