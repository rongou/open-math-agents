import Mathlib

/-!
# Momentum and energy conservation for the Landau particle system

Yeoneung Kim, Donghyun Lee, and Sung-Jun Son,
*Convergence of Alternating Score–System Iterations for Regularized Landau Particle Dynamics*,
Proposition 5.2, equations (2.4) and (5.5). https://arxiv.org/abs/2610.25780

An even, symmetric collision operator that annihilates the relative position conserves
empirical momentum and squared speed along every solution. The bounded continuous
score path is prescribed independently of the particle system.
-/

namespace OMA.S_arxiv_2610_25780

open scoped InnerProductSpace


abbrev Velocity (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def force {d N : ℕ} (A : Velocity d → Velocity d →L[ℝ] Velocity d)
    (s : Velocity d → Velocity d) (z : Fin N → Velocity d) (i : Fin N) : Velocity d :=
  (-(N : ℝ)⁻¹) • ∑ j, A (z i - z j) (s (z i) - s (z j))

theorem main : ∀ (d N : ℕ) (_hN : 0 < N) (T : ℝ) (_hT : 0 < T)
    (A : Velocity d → Velocity d →L[ℝ] Velocity d)
    (_hAb : ∃ M : ℝ, ∀ x, ‖A x‖ ≤ M)
    (_hAl : ∃ L : NNReal, LipschitzWith L A)
    (even : ∀ x, A (-x) = A x)
    (symm : ∀ x u v, ⟪u, A x v⟫_ℝ = ⟪A x u, v⟫_ℝ)
    (radial : ∀ x, A x x = 0)
    (s : ℝ → Velocity d → Velocity d)
    (_hs : ContinuousOn (fun p : ℝ × Velocity d => s p.1 p.2)
      ((Set.Icc 0 T).prod Set.univ))
    (_hsb : ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ x, ‖s t x‖ ≤ M)
    (z : ℝ → Fin N → Velocity d)
    (ode : ∀ t ∈ Set.Icc 0 T, ∀ i,
      HasDerivWithinAt (fun u => z u i) (force A (s t) (z t) i) (Set.Icc 0 T) t),
    ∀ t ∈ Set.Icc 0 T,
      (N : ℝ)⁻¹ • (∑ i, z t i) = (N : ℝ)⁻¹ • (∑ i, z 0 i) ∧
      (N : ℝ)⁻¹ * (∑ i, ‖z t i‖ ^ 2) = (N : ℝ)⁻¹ * (∑ i, ‖z 0 i‖ ^ 2) := by
  sorry

end OMA.S_arxiv_2610_25780
