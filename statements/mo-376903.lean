import Mathlib

/-! # Topologies of level sets of nearby functions
Source: https://mathoverflow.net/questions/376903

Counterexample to stability from uniform closeness and regularity alone.
The manifold is the real line. A single fixed smooth function has arbitrarily
uniformly close smooth perturbations, with zero a regular value of both,
whose zero fibers are empty and nonempty respectively. Consequently they
are not even homeomorphic, and in particular cannot be diffeomorphic.
This addresses the general smooth case, not the optional harmonic case.
-/
namespace OMA.S_mo_376903
open scoped ContDiff

/-- Arbitrarily small uniform perturbations can change the topology of a
regular fiber, even for a fixed function on a smooth manifold. -/
theorem main :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧
      (∀ x : ℝ, deriv Φ x ≠ 0) ∧
      (¬ ∃ x : ℝ, Φ x = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ Ψ : ℝ → ℝ,
        ContDiff ℝ ∞ Ψ ∧
        (∀ x : ℝ, deriv Ψ x ≠ 0) ∧
        (∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∀ x : ℝ, dist (Φ x) (Ψ x) = δ) ∧
        (∃ x : ℝ, Ψ x = 0) ∧
        ¬ Nonempty ({x : ℝ // Φ x = 0} ≃ₜ {x : ℝ // Ψ x = 0}) := by
  sorry
end OMA.S_mo_376903
