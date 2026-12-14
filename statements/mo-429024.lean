import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Symmetry and nonnegativity of the Hörmander sum-of-squares operator

Source: https://mathoverflow.net/questions/429024 (question body).

The question considers a family of vector fields `X₁, …, Xₘ` and the associated Hörmander
sum-of-squares operator `L = ∑_{i=1}^m Xᵢ* Xᵢ` in a Dirichlet eigenvalue problem `L u = λ u`.
We formalize the abstract inner-product-space properties of `L = ∑ i : Fin m, (Xstar i).comp (X i)`
when each `Xstar i` is the formal adjoint of `X i` on a real inner product space `H`:
1. `L` is symmetric: `inner ℝ (L u) v = inner ℝ u (L v)`.
2. `L` is nonnegative with quadratic form `inner ℝ (L u) u = ∑ i : Fin m, ‖X i u‖ ^ 2 ≥ 0`.
3. Every eigenvalue `λ` of `L` (for a nonzero eigenvector `u`) satisfies `0 ≤ λ`.

Conventions: `H` is a real inner product space (`[NormedAddCommGroup H] [InnerProductSpace ℝ H]`),
`X, Xstar : Fin m → (H →ₗ[ℝ] H)` are linear operators satisfying the adjoint relation
`∀ i u v, inner ℝ (X i u) v = inner ℝ u (Xstar i v)`.

Credit: @yhay81

Not stated here: smoothness of Hörmander vector fields, boundary regularity at characteristic
points, and the PDE results of Derridj, Jerison, and Xu.
-/

namespace OMA.S_mo_429024

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (m : ℕ) (X Xstar : Fin m → (H →ₗ[ℝ] H)),
      (∀ i u v, inner ℝ (X i u) v = inner ℝ u (Xstar i v)) →
      let L : H →ₗ[ℝ] H := ∑ i : Fin m, (Xstar i).comp (X i)
      (∀ u v, inner ℝ (L u) v = inner ℝ u (L v)) ∧
      (∀ u, inner ℝ (L u) u = ∑ i : Fin m, ‖X i u‖ ^ 2 ∧ 0 ≤ inner ℝ (L u) u) ∧
      (∀ (lam : ℝ) (u : H), u ≠ 0 → L u = lam • u → 0 ≤ lam) := by
  sorry

end OMA.S_mo_429024
